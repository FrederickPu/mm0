import Lower.Basic

/-!
# The lowering compiler: proofs

A Lean proof of `P` in a context of hypotheses `h₁ … hₙ` lowers to an MM1
proof term of `G -> P`, where `G` is `T. /\ h₁ /\ … /\ hₙ` (left-nested), in
peano's deduction style (`settheory/zfbase.mm1`):

* a hypothesis is a projection of `G` (`anr`, `anwl anr`, …);
* `fun (h : P) => b` is `exp`, `fun (x : V) => b` is `iald`;
* application to a proof is `mpd` (or `absurd` for a negation), application
  to a term `t : V` instantiates `A. x P` at the class of `t`: by `eale` when
  that is a variable, and through `isset` (`eexda`, `mpi`) otherwise;
* `∃`/`∧`/`∨`/`↔`/`False` introduction and elimination are the
  corresponding lemmas;
* rewriting (`Eq.rec`, `Eq.mpr`, `congrArg`, instantiation) is `eqv`, which
  proves `H -> (P <-> Q)` for `Q` obtained from `P` by substituting classes
  for variables and renaming bound variables, from the bridge's congruence
  lemmas and `cbvald`/`cbvexd`.

Expressions are lowered with globally fresh bound-variable names; `eqv`
reconciles two lowerings of the same Lean type, which differ by renaming.
-/

namespace Lower

open Lean Meta

/-- A lowered proof: the MM1 term proves `G -> stmt` in the current context. -/
structure Pf where
  stmt : M
  pf : String
  deriving Inhabited

structure PCtx where
  V : Expr
  /-- The exact source instance used by semantic value constructors. -/
  setTheory : Option Expr := none
  /-- lowered expressions, so that the same Lean expression (in the same
  context) is always the same MM0 expression: fewer bound variables (MM0
  allows 55 per theorem) and fewer renamings -/
  cache : IO.Ref (Std.HashMap (Expr × Bool) M)
  /-- auxiliary theorems (large subproofs, extracted so that their internal
  bound variables count against their own MM0 limit of 55), and the name stem -/
  aux : IO.Ref (Array String)
  auxBase : String := "aux"
  /-- emit every subproof above a size as its own theorem, so mm0-rs names the failing step -/
  debugSplit : Bool := false
  sets : List (FVarId × String) := []
  props : List (FVarId × String) := []
  /-- Object-level Prop binders range over truth-value sets, not formula schemas. -/
  propValues : List (FVarId × String) := []
  /-- schematic variables: a predicate or function on `V` (with the bound
  variable it depends on), or a proposition variable -/
  schemas : List (FVarId × String × Option String) := []
  /-- Existential function witnesses represented by a set of ordered pairs.
  Proof elimination installs these only with checked graph laws. -/
  graphFunctions : List (FVarId × String) := []
  /-- the class parameters of a definition being lowered -/
  cvars : List (FVarId × String) := []
  hyps : Array (FVarId × M) := #[]

abbrev PM := ReaderT PCtx (StateRefT Nat MetaM)

/-- Set only by proof scheduling after the checked Nat prelude is emitted. -/
initialize natPreludeAvailable : IO.Ref Bool ← IO.mkRef false

def freshP (base : String := "v") : PM String :=
  modifyGet fun n => (s!"{base}{n}", n + 1)

def PCtx.G (c : PCtx) : M := c.hyps.foldl (fun g (_, h) => wa g h) wtru

/-- The projection of `G` onto the hypothesis `k` places from the end. -/
def proj : Nat → String
  | 0 => "anr"
  | k + 1 => s!"(anwl {proj k})"

def isV (ty : Expr) : PM Bool := do
  let c ← read
  if ty == c.V then return true
  isDefEq ty c.V

/-- Lean's Nat is represented by finite ordinals, not the whole MM0 nat sort. -/
def isNat (ty : Expr) : PM Bool := isDefEq ty (mkConst ``Nat)

/-- Recognize unsupported Bool data so it cannot fall through to Prop lowering.
Its representation must come from con-leche's ordinary inductive semantics. -/
def isBool (ty : Expr) : PM Bool := isDefEq ty (mkConst ``Bool)

/-- Is `t` a proof (its type a proposition)? -/
def isProof (t : Expr) : PM Bool := do
  try Meta.isProof t catch _ => return false

/-- A con-leche definition lowered to an MM0 `local def`: its MM0 name, its
parameters (name, and whether it is a class) and its body. -/
structure DefInfo where
  name : String
  /-- the MM0 parameters, with their kind: `cls`, `wff`, `bnd` (the bound
  variable of a function parameter), `fcls`/`fwff` (a function or predicate) -/
  params : Array (String × String)
  /-- the Lean parameters' kinds: `cls`, `wff`, or `fn` (two MM0 parameters) -/
  leanKinds : Array String := #[]
  /-- MM0 parameter `i` is the `perm[i]`-th in Lean order (bound parameters first) -/
  perm : Array Nat := #[]
  body : M
  deriving Inhabited

/-- The definitions lowered so far (by Lean name and by MM0 name), and the
declarations not yet printed. -/
structure DefReg where
  byLean : Std.HashMap Name DefInfo := {}
  byName : Std.HashMap String DefInfo := {}
  pending : Array String := #[]
  deriving Inhabited

initialize defRegistry : IO.Ref DefReg ← IO.mkRef {}

/-- A counter for the dummy names of lowered definitions (`q0`, `q1`, …), which
no theorem uses. -/
initialize defDummyCounter : IO.Ref Nat ← IO.mkRef 0

/-- The declarations of the definitions lowered since the last call. -/
def takePendingDefs : IO (Array String) :=
  defRegistry.modifyGet fun r => (r.pending, { r with pending := #[] })

/-- Schematic theorem parameters: functions/predicates and propositions. -/
def isGeneric (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun xs _ => xs.anyM fun x => do
    let t ← inferType x
    -- a function or predicate on `V`, or a proposition variable
    return (t.isForall && !(← Meta.isProp t)) || t.isProp

/-- The cache key of an expression: proof arguments of `Classical.choose` (and
of the branches of `dite`, through it) do not affect lowering, so they are
erased. -/
def cacheKey (e : Expr) : Expr :=
  e.replace fun s =>
    if s.isAppOfArity ``Classical.choose 3 then
      some (mkApp3 s.getAppFn s.appFn!.appFn!.appArg! s.appFn!.appArg! (mkConst `proof))
    else none

/-- A bare variable that is a bound argument (not a schematic variable). -/
def isBoundArg (v : String) : Bool :=
  !(v.startsWith "p" || v.startsWith "F" || v.startsWith "P")

/-- The bound variable a schematic `F` is substituted for, if `sbs` says so. -/
partial def M.sbsBound (F : String) : M → Option String
  | .app "sbs" [.var _, .var y, .var G] => if G == F then some y else none
  | .app "sb" [.var _, .var y, .var G] => if G == F then some y else none
  | .app _ as => as.foldl (fun r a => r <|> a.sbsBound F) none
  | _ => none

/-- The bound variables of a statement, in order (for `!!`). -/
partial def binders : M → List String
  | .app "al" [.var x, b] | .app "ex" [.var x, b] | .app "ab" [.var x, b] => x :: binders b
  | .app "sb" [a, .var y, p] | .app "sbs" [a, .var y, p] => binders a ++ y :: binders p
  | .app "sbc" [.var y, A, p] => binders A ++ y :: binders p
  | .app "imgc" [.var y, F, A] => y :: binders F ++ binders A
  -- a lowered definition's bound arguments: its bare variables that are not
  -- schematic (`p…`, `F…`, `P…`)
  | .app f as =>
    if f.startsWith "dc_" || f.startsWith "dw_" then
      as.foldl (fun acc a => match a with
        | .var v => if isBoundArg v then acc ++ [v] else acc
        | _ => acc ++ binders a) []
    else as.foldl (fun acc a => acc ++ binders a) []
  | .var _ => []

/-! ## Expressions -/

def classHeads : List String := ["cv", "upc", "unc", "pwc", "gch", "ab", "imgc", "ifc", "sbs", "nzc", "nsc", "nomc"]

/-- Substitute `r` for the variable `x` (as `cv x`, and as a bare variable). -/
partial def M.subst : M → String → M → M
  -- a compound class into `[t / y] p`: class substitution `sbc`
  | .app "sb" [.var t, y, p], x, r =>
    if t == x then (match r with
      | .app "cv" [v] => .app "sb" [v, y, p]
      | _ => .app "sbc" [y, r, p])
    else .app "sb" [.var t, y, M.subst p x r]
  | .app "cv" [.var y], x, r => if y == x then r else .app "cv" [.var y]
  | .var y, x, r => if y == x then (match r with | .app "cv" [v] => v | _ => .var y) else .var y
  | .app f as, x, r =>
    if ["wel", "eq", "sss", "wsng", "wupr", "wkp", "weqnt", "wtgu"].contains f &&
        as.contains (.var x) then
      match r with
      | .app "cv" [v] => .app f (as.map fun a => if a == .var x then v else a)
      | _ => .app "sbc" [.var x, r, .app f as]
    else .app f (as.map (M.subst · x r))

/-- Substitute `r` for the (propositional) variable `x`. -/
partial def M.substVar : M → String → M → M
  | .var y, x, r => if y == x then r else .var y
  | .app f as, x, r => .app f (as.map (M.substVar · x r))

/-- Expand a constant applied to arguments by its definition (whatever its
reducibility: con-leche marks its interface operators `irreducible`). -/
def deltaExpand? (e : Expr) : MetaM (Option Expr) := do
  let .const c lvls := e.getAppFn | return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  return some ((d.value.instantiateLevelParams d.levelParams lvls).beta e.getAppArgs)

/-- Rename the variable `x` to `y` everywhere. -/
partial def M.rename (x y : String) : M → M
  | .var z => .var (if z == x then y else z)
  | .app f as => .app f (as.map (M.rename x y))

/-- A definition's body at MM0 arguments. -/
partial def DefInfo.inst (d : DefInfo) (as : List M) : M :=
  (d.params.toList.zip as).foldl (init := d.body) fun b ((n, k), a) =>
    if k == "bnd" then (match a with | .var y => M.rename n y b | _ => b) else b.substVar n a

/-- Rename every bound variable to a fresh one. -/
partial def M.freshen (fresh : String → StateRefT Nat MetaM String) : M → StateRefT Nat MetaM M
  | .app f [.var x, b] =>
    if f == "al" || f == "ex" || f == "ab" then do
      let y ← fresh x
      return .app f [.var y, ← M.freshen fresh (M.rename x y b)]
    else return .app f [.var x, ← M.freshen fresh b]
  | .app "imgc" [.var x, F, A] => do
    let y ← fresh x
    return .app "imgc" [.var y, ← M.freshen fresh (M.rename x y F), ← M.freshen fresh A]
  -- a lowered definition's bound arguments (bare, non-schematic variables)
  | .app f as =>
    if f.startsWith "dc_" || f.startsWith "dw_" then do
      let mut as := as
      for a in as do
        if let .var v := a then
          if isBoundArg v then
            let y ← fresh v
            as := as.map (M.rename v y)
      return .app f (← as.mapM (M.freshen fresh))
    else return .app f (← as.mapM (M.freshen fresh))
  | .var x => return .var x

/-- Lift a predicate on set variables to class arguments through the existing
class-substitution operator. Compound arguments are never left unsubstituted. -/
def nativePredicate (f : String) (args : List M) : PM M := do
  let mut ns : List M := []
  let mut lifts : List (String × M) := []
  for C in args do
    match C with
    | .app "cv" [.var x] => ns := ns ++ [.var x]
    | _ =>
      let x ← freshP "v"
      ns := ns ++ [.var x]
      lifts := lifts ++ [(x, C)]
  return lifts.foldr (fun (x, C) p => .app "sbc" [.var x, C, p]) (.app f ns)

/-- This slice interprets one ambient SetTheory instance. Dropping the instance
argument must not silently identify operations from distinct source models. -/
def checkSourceApplication (fn : Expr) (args : Array Expr) : PM Unit := do
  let .const name _ := fn | return
  unless (`ConLeche).isPrefixOf name && args.size ≥ 2 do return
  let instType ← inferType args[1]!
  unless instType.isAppOfArity `ConLeche.SetTheory 1 do return
  let c ← read
  let some inst := c.setTheory | throwError "source SetTheory instance unavailable for {name}"
  unless (← isDefEq instType.appArg! c.V) && (← isDefEq args[1]! inst) do
    throwError "unsupported source SetTheory instance in {name}; model operations cannot be identified implicitly"

/-- The native predicates in tg.mm0 describe the current membership relation,
not an arbitrary source relation passed to IsTGUniverse or Equinumerous. -/
def checkSourceMembership (V mem : Expr) : PM Unit := do
  let c ← read
  let some inst := c.setTheory | throwError "source SetTheory instance unavailable for membership"
  unless ← isDefEq V c.V do throwError "unsupported source domain for native set-theory predicate"
  let expected ← mkAppOptM `ConLeche.SetTheory.Mem #[some c.V, some inst]
  unless ← isDefEq mem expected do
    throwError "unsupported source membership relation; native set-theory predicates require the current instance"

mutual
partial def lP (e : Expr) : PM M := do
  let e := (← instantiateMVars e).headBeta
  if ← isBool (← inferType e) then
    throwError "unsupported Bool data: con-leche's deep inductive interpretation is required; this is not a proposition: {e}"
  let r := (← read).cache
  if let some m := (← r.get)[(cacheKey e, true)]? then return m
  let m ← lPRaw e
  r.modify (·.insert (cacheKey e, true) m)
  return m

partial def lC (e : Expr) : PM M := do
  let e := (← instantiateMVars e).headBeta
  if ← isBool (← inferType e) then
    throwError "unsupported Bool data: con-leche's deep inductive interpretation is required: {e}"
  -- Prop has two connected views. In value position use the source's actual
  -- truth-value constructors; never use a formula variable as a class value.
  if e.isProp then
    return ← sourceValue `ConLeche.SetTheory.univZero #[]
  let ty ← inferType e
  if ty.isProp then
    if let .fvar id := e then
      if let some p := (← read).propValues.lookup id then return cv p
    return ← sourceValue `ConLeche.SetTheory.truthVal #[e]
  if ← isProof e then
    -- Validate the proposition before erasing its proof. In particular a proof
    -- about unsupported Bool data cannot bypass the deep-data boundary.
    let _ ← lP ty
    return ← sourceValue `ConLeche.SetTheory.pt #[]
  let r := (← read).cache
  if let some m := (← r.get)[(cacheKey e, false)]? then return m
  let m ← lCRaw e
  r.modify (·.insert (cacheKey e, false) m)
  return m

/-- Build a semantic value with the current source V and SetTheory instance,
then lower its source body through the ordinary definition registry. -/
partial def sourceValue (name : Name) (args : Array Expr) : PM M := do
  let c ← read
  let some inst := c.setTheory | throwError "source SetTheory instance unavailable for {name}"
  let value ← mkAppOptM name (#[some c.V, some inst] ++ args.map some)
  lC value

/-- The source's Prop-universe guard for a deeply represented proposition. -/
partial def propGuard (C : M) : PM M := do
  return wcel C (← sourceValue `ConLeche.SetTheory.univZero #[])

/-- The logical observation of a deeply represented proposition value. -/
partial def propTruth (C : M) : PM M := do
  return wcel (← sourceValue `ConLeche.SetTheory.pt #[]) C

partial def lPRaw (e : Expr) : PM M := do
  let e := (← instantiateMVars e).headBeta
  match e with
  | .mdata _ b => lP b
  | .forallE n ty body bi =>
    if ty.isProp then
      withLocalDecl n bi ty fun P => do
        let p ← freshP "prop"
        withReader (fun c => { c with propValues := (P.fvarId!, p) :: c.propValues }) do
          return wal p (wi (← propGuard (cv p)) (← lP (body.instantiate1 P)))
    else if ← isBool ty then
      throwError "unsupported Bool quantification: con-leche's deep inductive interpretation is required: {e}"
    else if ← isNat ty then
      withLocalDecl n bi ty fun x => do
        let nm ← freshP (baseName n)
        withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
          return wal nm (wi (wcel (cv nm) (.app "nomc" [])) (← lP (body.instantiate1 x)))
    else if ← isV ty then
      withLocalDecl n bi ty fun x => do
        let nm ← freshP (baseName n)
        withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
          return wal nm (← lP (body.instantiate1 x))
    else
      if body.hasLooseBVar 0 then throwError "dependent implication: {e}"
      return wi (← lP ty) (← lP (body.lowerLooseBVars 1 1))
  | _ =>
  let fn := e.getAppFn
  let args := e.getAppArgs
  checkSourceApplication fn args
  match fn, args.size with
  | .const ``True _, 0 => return wtru
  | .const ``False _, 0 => return wfal
  | .const ``Not _, 1 => return wn (← lP args[0]!)
  | .const ``And _, 2 => return wa (← lP args[0]!) (← lP args[1]!)
  | .const ``Or _, 2 => return wo (← lP args[0]!) (← lP args[1]!)
  | .const ``Iff _, 2 => return wb (← lP args[0]!) (← lP args[1]!)
  | .const ``Eq _, 3 =>
    if (← isV args[0]!) || (← isNat args[0]!) then return wceq (← lC args[1]!) (← lC args[2]!)
    if ← isBool args[0]! then
      throwError "unsupported Bool equality: con-leche's deep inductive interpretation is required: {e}"
    -- equality of propositions is the biconditional
    if args[0]!.isProp then return wb (← lP args[1]!) (← lP args[2]!)
    -- equality of functions on `V` is pointwise
    if let .forallE n dom _ _ := (← whnf args[0]!) then
      if ← isV dom then
        return ← withLocalDecl n .default dom fun x => do
          let nm ← freshP (baseName n)
          withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
            let l := (mkApp args[1]! x).headBeta; let r := (mkApp args[2]! x).headBeta
            if (← inferType l).isProp then return wal nm (wb (← lP l) (← lP r))
            return wal nm (wceq (← lC l) (← lC r))
    throwError "equality at an unsupported type: {e}"
  | .const ``Ne _, 3 => return wn (wceq (← lC args[1]!) (← lC args[2]!))
  | .const ``Nat.lt _, 2 => return wcel (← lC args[0]!) (← lC args[1]!)
  | .const ``Nat.le _, 2 =>
    let a ← lC args[0]!; let b ← lC args[1]!
    return wo (wcel a b) (wceq a b)
  | .const ``LT.lt _, 4 =>
    unless (← isNat args[0]!) &&
        (← isDefEq (mkAppN fn (args.extract 0 2)) (mkConst ``Nat.lt)) do
      throwError "unsupported source order instance: {e}"
    return wcel (← lC args[2]!) (← lC args[3]!)
  | .const ``LE.le _, 4 =>
    unless (← isNat args[0]!) &&
        (← isDefEq (mkAppN fn (args.extract 0 2)) (mkConst ``Nat.le)) do
      throwError "unsupported source order instance: {e}"
    let a ← lC args[2]!; let b ← lC args[3]!
    return wo (wcel a b) (wceq a b)
  | .const ``Exists _, 2 =>
    lambdaTelescope (← etaExpand args[1]!) fun xs body => do
      let #[x] := xs | throwError "Exists of a non-unary lambda: {e}"
      let ty ← inferType x
      if ty.isProp then
        let p ← freshP "prop"
        return ← withReader (fun c => { c with propValues := (x.fvarId!, p) :: c.propValues }) do
          pure (wex p (wa (← propGuard (cv p)) (← lP body)))
      unless (← isV ty) || (← isNat ty) do
        throwError "unsupported existential witness type; a deep interpretation is required: {ty}"
      let nm ← freshP (baseName (← x.fvarId!.getUserName))
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        let P ← lP body
        if ← isNat (← inferType x) then
          return wex nm (wa (wcel (cv nm) (.app "nomc" [])) P)
        return wex nm P
  | .const `ConLeche.SetTheory.Mem _, 4 => return wcel (← lC args[2]!) (← lC args[3]!)
  | .const `ConLeche.IsTGUniverse _, 3 =>
    -- the fourth clause quantifies over a Lean function; `tg.mm0`'s `wtgu`
    -- states the same with the bijection as a set of pairs (`weqnt`).
    -- `wtgu` takes the set, not its class
    checkSourceMembership args[0]! args[1]!
    nativePredicate "wtgu" [← lC args[2]!]
  | .const `ConLeche.Equinumerous _, 4 =>
    checkSourceMembership args[0]! args[1]!
    nativePredicate "weqnt" [← lC args[2]!, ← lC args[3]!]
  | .fvar id, 0 =>
    if let some p := (← read).propValues.lookup id then return ← propTruth (cv p)
    match (← read).props.lookup id with
    | some x => return .var x
    | none => match (← read).schemas.lookup id with
      | some (p, none) => return .var p
      | _ => throwError "free variable is not a proposition: {e}"
  | .fvar id, 1 =>
    -- a schematic predicate applied to a set: MM0's substitution `[t / y] p`
    match (← read).schemas.lookup id with
    | some (p, some y) =>
      match ← lC args[0]! with
      | .app "cv" [.var t] => return .app "sb" [.var t, .var y, .var p]
      | C => return .app "sbc" [.var y, C, .var p]
    | _ => throwError "unsupported application of a free variable: {e}"
  | .const c _, _ =>
    -- con-leche's propositional definitions are MM0 definitions (or, if
    -- higher-order, expanded)
    if let some d ← ensureDef c fn.constLevels! then
      let as := dropUnivInst args
      if let some ms ← defArgs d as then return .app d.name ms
    match ← deltaExpand? e with
    | some e' => lP e'
    | none => throwError "unsupported proposition: {e}"
  | _, _ => throwError "unsupported proposition: {e}"

/-- Lower a con-leche definition to an MM0 `local def` (once), if its
parameters are sets and propositions: `dc_…` for a class, `dw_…` for a
formula. Higher-order definitions return `none` (they are expanded). -/
partial def ensureDef (c : Name) (lvls : List Level) : PM (Option DefInfo) := do
  if let some d := (← defRegistry.get).byLean[c]? then return some d
  unless (`ConLeche).isPrefixOf c do return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  let v := d.value.instantiateLevelParams d.levelParams lvls
  lambdaTelescope v fun xs body => do
    if xs.size < 2 then return none
    unless (← inferType xs[1]!).isAppOf `ConLeche.SetTheory do return none
    let mut ps : Array (String × String) := #[]
    let mut lk : Array String := #[]
    let mut cvs : List (FVarId × String) := []
    let mut pvs : List (FVarId × String) := []
    let mut sch : List (FVarId × String × Option String) := []
    for x in xs.extract 2 xs.size do
      let t ← inferType x
      if ← isDefEq t xs[0]! then
        let n := s!"Fq{ps.size}"; ps := ps.push (n, "cls"); lk := lk.push "cls"; cvs := (x.fvarId!, n) :: cvs
      else if t.isProp then
        let n := s!"Pq{ps.size}"; ps := ps.push (n, "wff"); lk := lk.push "wff"; pvs := (x.fvarId!, n) :: pvs
      else if let .forallE _ dom cod _ := t then
        unless ← isDefEq dom xs[0]! do return none
        let y := s!"yq{ps.size}"
        let cls := !cod.isProp
        let n := s!"{if cls then "Fq" else "pq"}{ps.size + 1}"
        ps := ps.push (y, "bnd") |>.push (n, if cls then "fcls" else "fwff"); lk := lk.push "fn"
        sch := (x.fvarId!, n, some y) :: sch
      else return none
    let isProp := (← inferType body).isProp
    let cache ← IO.mkRef {}
    let sub := fun (ctx : PCtx) => { ctx with V := xs[0]!, setTheory := some xs[1]!, sets := [], props := pvs, propValues := [], schemas := sch, graphFunctions := [], hyps := #[], cvars := cvs, cache }
    let B ← withReader sub (if isProp then lP body else lC body)
    -- its binders get reserved names, distinct from every theorem's
    let B ← (M.freshen (fun _ => defDummyCounter.modifyGet fun n => (s!"q{n}", n + 1)) B : StateRefT Nat MetaM M)
    let stem := ((c.toString.replace "ConLeche.SetTheory." "").replace "ConLeche." "").replace "." "_"
    let name := (if isProp then "dw_" else "dc_") ++ stem
    let bnds := ps.toList.filterMap fun (n, k) => if k == "bnd" then some n else none
    let dummies := (binders B).eraseDups.filter (!bnds.contains ·)
    -- MM0 order: the bound parameters first
    let perm := (List.range ps.size).filter (fun i => ps[i]!.2 == "bnd") ++
      (List.range ps.size).filter (fun i => ps[i]!.2 != "bnd")
    let ps' := perm.toArray.map (ps[·]!)
    let deps := ""
    -- a function or predicate parameter depends on its own bound variable (the
    -- Lean-order entry before it)
    let pdecl := String.join (perm.map fun i => match ps[i]! with
      | (n, "bnd") => s!" \{{n}: nat}"
      | (n, "cls") => s!" ({n}: set{deps})"
      | (n, "wff") => s!" ({n}: wff{deps})"
      | (n, k) => s!" ({n}: {if k == "fcls" then "set" else "wff"} {ps[i - 1]!.1})")
    let dd := if dummies.isEmpty then "" else s!" \{{" ".intercalate (dummies.map ("." ++ ·))}: nat}"
    let ann := if ps.isEmpty then "" else "@_ "
    let text := s!"{ann}local def {name}{pdecl}{dd}: {if isProp then "wff" else "set"}{deps} =\n  $ {B} $;"
    let di : DefInfo := { name, params := ps', perm := perm.toArray, leanKinds := lk, body := B }
    defRegistry.modify fun r =>
      { r with byLean := r.byLean.insert c di, byName := r.byName.insert name di, pending := r.pending.push text }
    return some di

/-- The MM0 arguments of a lowered definition at the Lean arguments `as` (a
function argument gives its bound variable and its body). -/
partial def defArgs (d : DefInfo) (as : Array Expr) : PM (Option (List M)) := do
  if as.size != d.leanKinds.size then return none
  let mut out : Array M := #[]
  for (a, k) in as.zip d.leanKinds do
    match k with
    | "cls" => out := out.push (← lC a)
    | "wff" => out := out.push (← lP a)
    | _ =>
      let r ← lambdaTelescope (← etaExpand a) fun ys body => do
        let #[yv] := ys | return none
        let y ← freshP "y"
        withReader (fun c => { c with sets := (yv.fvarId!, y) :: c.sets }) do
          let b ← if (← inferType body).isProp then lP body else lC body
          return some (y, b)
      let some (y, b) := r | return none
      -- (no eta-contraction: each application keeps its own bound variable, so
      -- nested applications never share one)
      out := out.push (.var y) |>.push b
  -- into MM0 order
  let perm := if d.perm.isEmpty then (List.range out.size).toArray else d.perm
  return some (perm.toList.map (out[·]!))

partial def lCRaw (e : Expr) : PM M := do
  let e := (← instantiateMVars e).headBeta
  if let .lit (.natVal n) := e then
    return (List.range n).foldl (fun C _ => .app "nsc" [C]) (.app "nzc" [])
  let fn := e.getAppFn
  let args := e.getAppArgs
  checkSourceApplication fn args
  match fn with
  | .const ``Nat.zero _ =>
    unless args.isEmpty do throwError "over-applied Nat.zero"
    return .app "nzc" []
  | .const ``Nat.succ _ =>
    unless args.size == 1 do throwError "under/over-applied Nat.succ"
    return .app "nsc" [← lC args[0]!]
  | .const ``Nat.add _ =>
    unless args.size == 2 do throwError "under/over-applied Nat.add"
    if let .lit (.natVal n) := (← whnf args[1]!) then
      return (List.range n).foldl (fun C _ => .app "nsc" [C]) (← lC args[0]!)
    throwError "Nat.add requires set-level recursion for nonliteral second arguments: {e}"
  | .const ``HAdd.hAdd _ =>
    unless args.size == 6 && (← isNat args[0]!) && (← isNat args[1]!) &&
        (← isNat args[2]!) &&
        (← isDefEq (mkAppN fn (args.extract 0 4)) (mkConst ``Nat.add)) do
      throwError "unsupported addition instance: {e}"
    lC (mkApp2 (mkConst ``Nat.add) args[4]! args[5]!)
  | .const ``OfNat.ofNat _ =>
    unless args.size == 3 && (← isNat args[0]!) do throwError "unsupported numeral: {e}"
    -- OfNat Nat n need not return n: a source may supply a custom instance.
    -- Read its actual value by definitional reduction, not its numeral index.
    let value ← whnf e
    if value == e then throwError "unsupported source numeral instance: {e}"
    lC value
  | .const `ConLeche.SetTheory.vnat _ =>
    unless args.size == 3 do throwError "under/over-applied vnat"
    -- Transitional finite-ordinal translation; the full represented Nat
    -- interface must follow the source's SetModel/Value.lean semantics.
    lC args[2]!
  | .proj _ _ _ =>
    let fn' ← whnf fn
    if fn' == fn then throwError "unsupported projected operation: {e}"
    lC (mkAppN fn' args)
  | .mdata _ b => lC (mkAppN b args)
  | .fvar id =>
    if let some X := (← read).cvars.lookup id then
      unless args.isEmpty do throwError "applied class parameter: {e}"
      return .var X
    if args.size == 1 then
      if let some G := (← read).graphFunctions.lookup id then
        let C ← lC args[0]!
        let v ← freshP "v"
        let p ← freshP "p"
        let fiber (x : String) := wex p (wa (.app "wel" [.var p, .var G])
          (.app "wkp" [.var x, .var v, .var p]))
        let body ← match C with
          | .app "cv" [.var x] => pure (fiber x)
          | _ => do
            let x ← freshP "x"
            pure (wex x (wa (wceq (cv x) C) (fiber x)))
        return .app "gch" [.app "ab" [.var v, body]]
      -- a schematic function applied to a set: `S[t / y] F`
      match (← read).schemas.lookup id with
      | some (f, some y) =>
        match ← lC args[0]! with
        | .app "cv" [.var t] => return .app "sbs" [.var t, .var y, .var f]
        | C => throwError "schematic function at a compound term {C}"
      | _ => throwError "applied free variable: {e}"
    unless args.isEmpty do throwError "applied free variable: {e}"
    match (← read).sets.lookup id with
    | some x => return cv x
    | none => throwError "free variable is not a set: {e}"
  | .const ``ite _ =>
    if args.size != 5 then throwError "ite: {e}"
    return .app "ifc" [← lP args[1]!, ← lC args[3]!, ← lC args[4]!]
  | .const ``dite _ =>
    if args.size != 5 then throwError "dite: {e}"
    -- the branches' proof arguments only occur in proofs, which are not lowered here
    let br (f : Expr) : PM M := do lambdaTelescope (← etaExpand f) fun _ b => lC b
    return .app "ifc" [← lP args[1]!, ← br args[3]!, ← br args[4]!]
  | .const `ConLeche.SetTheory.image _ =>
    if args.size != 4 then throwError "image: {e}"
    lambdaTelescope (← etaExpand args[2]!) fun xs body => do
      let #[x] := xs | throwError "image of a non-unary function"
      let y ← freshP "y"
      withReader (fun c => { c with sets := (x.fvarId!, y) :: c.sets }) do
        return .app "imgc" [.var y, ← lC body, ← lC args[3]!]
  | .const ``Classical.choose _ =>
    -- `Classical.choose (h : ∃ x, p x)` is `gch {x | p}`
    lambdaTelescope (← etaExpand args[1]!) fun xs body => do
      let #[x] := xs | throwError "choose of a non-unary predicate: {e}"
      let nm ← freshP (baseName (← x.fvarId!.getUserName))
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        return .app "gch" [.app "ab" [.var nm, ← lP body]]
  | .const c _ =>
    match opTable.lookup c with
    | some t => return .app t (← (dropUnivInst args).toList.mapM lC)
    | none =>
      -- con-leche's definitions are MM0 definitions (or, if higher-order,
      -- expanded)
      if let some d ← ensureDef c fn.constLevels! then
        let as := dropUnivInst args
        if let some ms ← defArgs d as then return .app d.name ms
      match ← deltaExpand? e with
      | some e' => lC e'
      | none => throwError "unsupported set constant {c}"
  | _ => throwError "unsupported set term: {e}"
end

/-! ## Equivalence proofs -/

/-- The congruence lemma (deduction form, one hypothesis per argument) of an
MM0 term. -/
def eqdFor : String → Option String
  | "im" => "imeqd" | "not" => "noteqd" | "an" => "aneqd" | "or" => "oreqd"
  | "iff" => "bieqd" | "wcel" => "wceleqd" | "eqs" => "eqseqd" | "eq" => "eqeqd"
  | "upc" => "upceqd" | "unc" => "unceqd" | "pwc" => "pwceqd" | "gch" => "gcheqd" | "ifc" => "ifceqd"
  | "wel" => "weleqd" | "sss" => "ssseqd" | "weqnt" => "weqnteqd"
  | "wkp" => "wkpeqd" | "wsng" => "wsngeqd" | "wupr" => "wupreqd"
  | "nsc" => "nsceqd" | "nindc" => "nindceqd"
  | _ => none

/-- The congruence lemma of a term, including the lowered definitions
(`derive-eq` names them `{name}eqd`). -/
def eqdForM (f : String) : IO (Option String) := do
  if let some l := eqdFor f then return some l
  if let some d := (← defRegistry.get).byName[f]? then
    if d.params.size > 0 then return some s!"{f}eqd"
  return none

def isClass : M → Bool
  | .app f _ => classHeads.contains f || ["nzc","nsc","nomc"].contains f || f.startsWith "dc_"
  -- schematic class variables are named `F…` (`introBinders`); set variables
  -- only occur under `cv`
  | .var n => n.startsWith "F"

partial def gReplace (A B : M) (P : M) : M :=
  if P == A then B else match P with
  | .var _ => P
  | .app f as => .app f (as.map (gReplace A B))

mutual
/-- One reduction step of a substitution `[t / y] B` or `S[t / y] B` whose body
is concrete (or which substitutes `y` for itself): the result, and a closed
proof of `P <-> result` (or `P == result`). A body that is a schematic
variable cannot be reduced. -/
partial def sbStep (P : M) : PM (Option (M × String)) := do
  match P with
  | .app "ex" [.var x, .app "an" [.app "eqs" [.app "cv" [.var y],C],B]] =>
    if x == y && !C.vars.contains x then
      return some (.app "sbc" [.var x,C,B], s!"(bicom (!! sbcex {x}))")
    return none
  | .app "sbc" [.var y,.app "cv" [.var t],B] =>
    if B matches .var _ then return none
    if t == y then return some (B, s!"(bitr (!! sbccv {y}) (!! sbid {y}))")
    let Bt := B.subst y (cv t)
    let e ← eqv [(y,cv t,"cveq")] B Bt
    return some (Bt, s!"(bitr (!! sbccv {y}) (!! sbe {y} {e}))")
  | .app "sbc" [.var x,C,.app "ex" [.var y,B]] =>
    if x != y && !C.vars.contains y then
      return some (wex y (.app "sbc" [.var x,C,B]), s!"(!! sbc_ex {x} {y})")
    return none
  | .app "sbc" [.var x,C,.app "an" [A,B]] =>
    if !A.vars.contains x then
      return some (wa A (.app "sbc" [.var x,C,B]), s!"(!! sbc_anr {x})")
    return none
  | .app "sb" [.var t, .var y, B] =>
    if t == y then return some (B, s!"(!! sbid {y})")
    if B matches .var _ then return none
    let Bt := B.subst y (cv t)
    let e ← eqv [(y, cv t, "cveq")] B Bt
    return some (Bt, s!"(!! sbe {y} \{{e} : $ (im (eq {y} {t}) (iff {B} {Bt})) $})")
  | .app "sbs" [.var t, .var y, B] =>
    if t == y then return some (B, s!"(!! sbsid {y})")
    if B matches .var _ then return none
    let Bt := B.subst y (cv t)
    let e ← eqv [(y, cv t, "cveq")] B Bt
    return some (Bt, s!"(!! sbsie {y} \{{e} : $ (im (eq {y} {t}) (eqs {B} {Bt})) $})")
  | _ => return none

/-- Unfold a lowered definition. -/
partial def unfoldDef (P : M) : PM (Option M) := do
  let .app f as := P | return none
  let some d := (← defRegistry.get).byName[f]? | return none
  let B := d.inst as
  -- the declared dummy names: mm0-rs unfolds a definition with them
  return some B

/-- A congruence lemma, with the bound arguments of a lowered definition named
(`derive-eq` binds them; mm0-rs cannot infer them). `G` is inferred; the bound
variables must be passed, whatever they are named. -/
partial def boundNames (f : String) (as : List M) (l : String) : IO String := do
  let bs := match (← defRegistry.get).byName[f]? with
    | some d => (d.params.toList.zip as).filterMap fun ((_, k), a) =>
      if k == "bnd" then match a with | .var v => some v | _ => none else none
    | none =>
      if f.startsWith "dc_" || f.startsWith "dw_" then
        as.filterMap fun a => match a with | .var v => if isBoundArg v then some v else none | _ => none
      else []
  return if bs.isEmpty then l else s!"!! {l} {" ".intercalate bs}"

/-- The variable-like names in a proof text (a letter stem and a number). -/
partial def pfNames (s : String) : List String :=
  -- one pass over the text
  let (set, cur) := s.foldl (init := ((∅ : Std.HashSet String), "")) fun (set, cur) c =>
    if c.isAlphanum then (set, cur.push c)
    else (if cur.length > 1 && cur.front.isLower && cur.back.isDigit then set.insert cur else set, "")
  let set := if cur.length > 1 && cur.front.isLower && cur.back.isDigit then set.insert cur else set
  set.toList

/-- `eqv s P Q`: a proof of `H -> (P <-> Q)` (or `H -> P == Q` for classes),
where each `(x, C, p)` in `s` says that `p` proves `H -> cv x == C`, and `Q` is
`P` with the `cv x` replaced and bound variables possibly renamed. -/
partial def propStep (P : M) : Option (M × String) :=
  match P with
  | .app "not" [A] =>
    -- Falsity is represented by `not tru`, so it is already normal.
    if A == wfal then some (wtru,"(ibii (a1i itru) (a1i notfal))") else none
  | .app "an" [A,B] =>
    if A == wtru then some (B,"(ax_mp bian1 itru)")
    else if B == wtru then some (A,"(ax_mp bian2 itru)")
    else if A == wfal then some (wfal,"(ibii anl efal)")
    else if B == wfal then some (wfal,"(ibii anr efal)") else none
  | .app "or" [A,B] =>
    if A == wtru then some (wtru,"(ibii (a1i itru) orl)")
    else if B == wtru then some (wtru,"(ibii (a1i itru) orr)")
    else if A == wfal then some (B,"(ibii (eori efal id) orr)")
    else if B == wfal then some (A,"(ibii (eori id efal) orl)") else none
  | .app "im" [A,B] =>
    if A == wtru then some (B,"(ibii (mpi itru id) ax_1)")
    else if A == wfal then some (wtru,"(ibii (a1i itru) (a1i efal))")
    else if B == wtru then some (wtru,"(ibii (a1i itru) (a1i (a1i itru)))")
    else if B == wfal then some (wn A,"imfal") else none
  | .app "iff" [A,B] =>
    if B == wtru then some (A,"eqtru")
    else if A == wtru then some (B,"(bitr bicomb eqtru)")
    else if B == wfal then some (wn A,"eqfal")
    else if A == wfal then some (wn B,"(bitr bicomb eqfal)") else none
  | _ => none

/-- Checked propositional constant simplifications. Native definitions are
unchanged; reflexive class equality may optionally be simplified as well. -/
partial def logicalNormalize (P : M) (reflexiveEq : Bool := false) : PM (M × String) := do
  if reflexiveEq then
    if let .app "eqs" [A,B] := P then
      if A == B then
        return (wtru,s!"(ibii (a1i itru) (a1i (! eqsid $ {A} $)))")
  let .app f args := P | return (P,s!"(! biid $ {P} $)")
  unless ["not","im","an","or","iff"].contains f do return (P,s!"(! biid $ {P} $)")
  let children ← args.mapM (logicalNormalize · reflexiveEq)
  let Q := .app f (children.map (·.1))
  let mut proof := s!"(! biid $ {P} $)"
  if P != Q then
    let some lemma := eqdFor f | throwError "missing logical congruence for {f}"
    let ps ← (args.zip children).mapM fun (a,(b,e)) => do
      if a == b then return s!"(a1i (! biid $ {a} $))"
      return s!"(a1i {e})"
    proof := s!"(trud ({lemma} {" ".intercalate ps}))"
  if let some (R,e) := propStep Q then
    return (R,s!"\{(bitr {proof} {e}) : $ (iff {P} {R}) $}")
  return (Q,s!"\{{proof} : $ (iff {P} {Q}) $}")

/-- Find the formula of a source truth value, also through source aliases such
as eqv. Unfolding their class definitions is ordinary definitional equality. -/
partial def propValueFormula (C : M) : PM (Option M) := do
  if let .app name [R] := C then
    if let some definition := (← defRegistry.get).byLean[`ConLeche.SetTheory.truthVal]? then
      if name == definition.name then return some R
  if let some body ← unfoldDef C then return ← propValueFormula body
  return none

/-- Observe a source truth value through point membership. The two directions
are citations of mechanically lowered source theorems, not a definitional
identification of a class with a formula. Main emits their dependencies. -/
partial def propTruthStep (P : M) : PM (Option (M × String)) := do
  let .app "wcel" [point,C] := P | return none
  let some R ← propValueFormula C | return none
  unless point == (← sourceValue `ConLeche.SetTheory.pt #[]) do return none
  let z ← freshP "truth"
  let atZ := s!"(ax_mp (!! eal {z}) (! cl_of_mem_truthVal {z} $ {R} $))"
  let branch := s!"(syl {atZ} (syl (bi2i cvel) anr))"
  let backward := s!"(syl (!! eex {z} {branch}) (bi1i (!! df_clel {z})))"
  let forward := s!"(! cl_pt_mem_truthVal $ {R} $)"
  return some (R,s!"\{(ibii {backward} {forward}) : $ {wb P R} $}")

partial def eqv (s : List (String × M × String)) (P Q : M) : PM String := withIncRecDepth do
  -- Use the checked prelude correspondence, rather than identifying the two
  -- definitions or unfolding them into unrelated class expressions.
  if ← natPreludeAvailable.get then
    match P,Q with
    | .app "nzc" [], .app "dc_empty" [] => return "(a1i nat_zero_eq)"
    | .app "dc_empty" [], .app "nzc" [] => return "(a1i (eqscom nat_zero_eq))"
    | .app "nsc" [A], .app "dc_vsucc" [.app "cv" [.var y]] =>
      return s!"(eqstrd (nsceqd {← eqv s A (cv y)}) (a1i (!! nat_succ_eq {y})))"
    | .app "dc_vsucc" [A], .app "nsc" [.app "cv" [.var y]] =>
      return s!"(eqstrd (dc_vsucceqd {← eqv s A (cv y)}) (a1i (eqscom (!! nat_succ_eq {y}))))"
    | _,_ => pure ()
  -- A reflexive formula containing binders still has to name those binders.
  -- Otherwise unfolding a definition can leave its dummy metavariables
  -- unconstrained behind a schematic `biidd`/`eqsidd` application.
  if P == Q && (P.vars.all fun v => !(s.any (·.1 == v))) then
    if (binders P).isEmpty then return if isClass P then "eqsidd" else "biidd"
    -- Prove the binder-explicit reflexivity closed, then weaken it. The
    -- surrounding context may already mention these bound names.
    if let some (_,pr) ← sbStep P then
      return if isClass P then s!"(a1i (eqstr {pr} (eqscom {pr})))"
        else s!"(a1i (bitr {pr} (bicom {pr})))"
    return s!"(a1i (trud {← eqvApp [] P Q}))"
  -- Keep the motive structurally intact while a class substitution is being
  -- proved. Constant reduction is a separate closed conversion afterwards.
  if s.isEmpty then
    if let some (P',proof) ← propTruthStep P then
      return s!"(bitrd (a1i {proof}) {← eqv s P' Q})"
    if let some (Q',proof) ← propTruthStep Q then
      return s!"(bitr4d {← eqv s P Q'} (a1i {proof}))"
    if let some (P',e) := propStep P then
      return s!"(bitrd (a1i \{{e} : $ (iff {P} {P'}) $}) {← eqv s P' Q})"
    if let some (Q',e) := propStep Q then
      return s!"(bitr4d {← eqv s P Q'} (a1i \{{e} : $ (iff {Q} {Q'}) $}))"
    let (P',pe) ← logicalNormalize P
    if P' != P then return s!"(bitrd (a1i {pe}) {← eqv s P' Q})"
    let (Q',qe) ← logicalNormalize Q
    if Q' != Q then return s!"(bitr4d {← eqv s P Q'} (a1i {qe}))"
  -- reduce a substitution into a concrete body first, on either side
  if let some (P', pr) ← sbStep P then
    let r ← eqv s P' Q
    return if isClass P then s!"(eqstrd (a1i {pr}) {r})" else s!"(bitrd (a1i {pr}) {r})"
  if let some (Q', pr) ← sbStep Q then
    let r ← eqv s P Q'
    return if isClass Q then s!"(eqstr4d {r} (a1i {pr}))" else s!"(bitr4d {r} (a1i {pr}))"
  match P, Q with
  -- a lowered definition against something else: unfold it (mm0-rs
  -- unfolds definitions, so the proof is the same)
  | .app f _, .app g _ =>
    if f != g then
      if let some P' ← unfoldDef P then return ← eqv s P' Q
      if let some Q' ← unfoldDef Q then return ← eqv s P Q'
    -- the same definition with different bound arguments: unfold both
    if f == g && P != Q then
      if let some d := (← defRegistry.get).byName[f]? then
        if d.params.any (·.2 == "bnd") then
          if let (.app _ as, .app _ bs) := (P, Q) then
            let differ := (d.params.toList.zip (as.zip bs)).any fun ((_, k), (a, b)) => k == "bnd" && a != b
            if differ then return ← eqv s (d.inst as) (d.inst bs)
    eqvApp s P Q
  | _, _ => eqvApp s P Q

partial def eqvApp (s : List (String × M × String)) (P Q : M) : PM String := do
  -- Native predicates use class substitution at compound arguments. Relate
  -- the variable instance to that substitution before rewriting the class.
  if let .app "sbc" [.var y,C,B] := Q then
    for (x,D,p) in s do
      if D == C && B.subst y (cv x) == P then
        let e ← eqv [(y,cv x,"cveq")] B P
        return s!"(bitrd (a1i (bitr (bicom (!! sbe {y} {e})) (bicom (!! sbccv {y})))) (!! sbceqd {y} {p}))"
  match P, Q with
  | .app "im" [A, F], .app "not" [B] =>
    if F == wfal then return s!"(bitrd {← eqv s (wi A wfal) (wi B wfal)} (a1i imfal))"
    throwError "eqv: {P} vs {Q}"
  | .app "not" [A], .app "im" [B, F] =>
    if F == wfal then return s!"(bitr4d {← eqv s (wn A) (wn B)} (a1i imfal))"
    throwError "eqv: {P} vs {Q}"
  -- class substitution: congruence in the class, and `sbc (cv t) y p` is
  -- `[t / y] p` (`sbccv`)
  | .app "sbc" [.var y, A, p0], .app "sbc" [.var y', B, p1] =>
    if y == y' && p0 == p1 then return s!"(!! sbceqd {y} {← eqv s A B})"
    let s' := (y,cv y',"(syl cveq anr)") :: s.map fun (v,C,p) => (v,C,s!"(anwl {p})")
    let cls ← eqv s A B
    let body ← eqv s' p0 p1
    return s!"(bitr4d (bitrd (a1i (!! sbcex {y})) (!! cbvexd {y} {y'} (aneqd (eqseqd (syl cveq anr) (anwl {cls})) {body}))) (a1i (!! sbcex {y'})))"
  | .app "sb" [.var t, .var y, p0], .app "sbc" [.var y', C, p1] =>
    if y != y' || p0 != p1 then throwError "eqv: {P} vs {Q}"
    return s!"(bitrd (a1i (bicom (!! sbccv {y}))) (!! sbceqd {y} {← eqv s (cv t) C}))"
  | .app "sbc" [.var y, C, p0], .app "sb" [.var t, .var y', p1] =>
    if y != y' || p0 != p1 then throwError "eqv: {P} vs {Q}"
    return s!"(bitrd (!! sbceqd {y} {← eqv s C (cv t)}) (a1i (!! sbccv {y})))"
  -- a substitution into a schematic variable itself: congruence in the
  -- substituted set
  | .app "sbs" [.var t, .var y, .var F], .app "sbs" [.var t', .var y', .var F'] =>
    if y != y' || F != F' then throwError "eqv: {P} vs {Q}"
    if t == t' then return "eqsidd"
    match s.find? (·.1 == t) with
    | some (_, .app "cv" [.var u], p) =>
      if u == t' then return s!"(syl (!! sbseq1c {y}) {if p == "cveq" then "id" else s!"(syl cvinj {p})"})"
      throwError "eqv: {P} vs {Q}"
    | _ => throwError "eqv: {P} vs {Q}"
  | .app "sb" [.var t, .var y, .var p0], .app "sb" [.var t', .var y', .var p1] =>
    if y != y' || p0 != p1 then throwError "eqv: {P} vs {Q}"
    if t == t' then return "biidd"
    match s.find? (·.1 == t) with
    | some (_, .app "cv" [.var u], p) =>
      if u == t' then return s!"(syl (!! sbeq1 {y}) {if p == "cveq" then "id" else s!"(syl cvinj {p})"})"
      throwError "eqv: {P} vs {Q}"
    | _ => throwError "eqv: {P} vs {Q}"
  | .var x, .var y =>
    if x == y then return "eqidd"
    match s.find? (·.1 == x) with
    | some (_, .app "cv" [.var u], p) =>
      if u != y then throwError "eqv: {P} vs {Q}"
      return if p == "cveq" then "id" else s!"(syl cvinj {p})"
    | _ => throwError "eqv: {P} vs {Q}"
  | .app "wtgu" [.var x], .app "wtgu" [.var y] =>
    if x == y then return "biidd"
    match s.find? (·.1 == x) with
    | some (_, .app "cv" [.var u], p) =>
      if u != y then throwError "eqv: {P} vs {Q}"
      -- `wtgueq` is derived in the bridge: `a = b -> (wtgu a <-> wtgu b)`
      -- under `eale`, `cveq` means the hypothesis is already `x = y` (`id`), as for `sbeq1`
      let eq := if p == "cveq" then "id" else s!"(syl cvinj {p})"
      return s!"(syl (!! wtgueq {x} {y}) {eq})"
    | _ => throwError "eqv: {P} vs {Q}"
  | .app "cv" [.var x], _ =>
    match s.find? (·.1 == x) with
    | some (_, C, p) =>
      if C == Q then return p
      -- the same up to unfolding and renaming
      return s!"(eqstrd {p} (a1i (trud {← eqv [] C Q})))"
    | none => if P == Q then return "eqsidd" else throwError "eqv: {P} vs {Q}"
  | .app "al" [.var x, P1], .app "al" [.var y, Q1] =>
    if x == y then return s!"(!! aleqd {x} {← eqv s P1 Q1})"
    let s' := (x, cv y, "(syl cveq anr)") :: s.map fun (v, C, p) => (v, C, s!"(anwl {p})")
    return s!"(!! cbvald {x} {y} {← eqv s' P1 Q1})"
  | .app "imgc" [.var x, F1, A1], .app "imgc" [.var y, F2, A2] =>
    if x == y then return s!"(!! imgceqd {x} {← eqv s F1 F2} {← eqv s A1 A2})"
    let s' := (x, cv y, "(syl cveq anr)") :: s.map fun (v, C, p) => (v, C, s!"(anwl {p})")
    return s!"(!! cbvimgcd {x} {y} {← eqv s' F1 F2} {← eqv s A1 A2})"
  | .app "ab" [.var x, P1], .app "ab" [.var y, Q1] =>
    if x == y then return s!"(!! abeqd {x} {← eqv s P1 Q1})"
    let s' := (x, cv y, "(syl cveq anr)") :: s.map fun (v, C, p) => (v, C, s!"(anwl {p})")
    return s!"(!! cbvabd {x} {y} {← eqv s' P1 Q1})"
  | .app "ex" [.var x, P1], .app "ex" [.var y, Q1] =>
    if x == y then return s!"(!! exeqd {x} {← eqv s P1 Q1})"
    let s' := (x, cv y, "(syl cveq anr)") :: s.map fun (v, C, p) => (v, C, s!"(anwl {p})")
    return s!"(!! cbvexd {x} {y} {← eqv s' P1 Q1})"
  | .app f as, .app g bs =>
    if f != g || as.length != bs.length then throwError "eqv: {P} vs {Q}"
    match ← eqdForM f with
    | some l =>
      -- (a lowered definition's bound arguments take no hypothesis)
      let d? := (← defRegistry.get).byName[f]?
      let mut pairs : List (M × M) := []
      let mut i := 0
      for p in as.zip bs do
        let drop := match d? with
          | some d => d.params[i]?.map (·.2) == some "bnd"
          | none => match p.1 with
            | .var v => (f.startsWith "dc_" || f.startsWith "dw_") && isBoundArg v
            | _ => false
        if !drop then pairs := pairs ++ [p]
        i := i + 1
      let native := ["wel","eq","wkp","wsng","wupr","sss","weqnt","wtgu"].contains f
      let ps ← pairs.mapM fun p =>
        if native && p.1 == p.2 then pure "eqidd" else eqv s p.1 p.2
      return s!"({← boundNames f as l} {" ".intercalate ps})"
    | none => throwError "eqv: no congruence lemma for {f}"
  | _, _ => throwError "eqv: {P} vs {Q}"

/-- Propositional rewriting under a proof of a proposition or its negation.
All conversions use logical congruence and checked propositional laws. -/
partial def eqvProp (control : M) (positive : Bool) (guard : String) (P Q : M)
    (rewriteControls : Bool := true) : PM String := withIncRecDepth do
  if (control == wtru && !positive) || (control == wfal && positive) then
    let target := if isClass P then wceq P Q else wb P Q
    return s!"\{(syl efal {guard}) : $ {wi (← read).G target} $}"
  if P == Q then
    if !isClass P then return s!"(a1i (! biid $ {P} $))"
    return ← eqv [] P Q
  if rewriteControls then
    if let .app "iff" [A,B] := P then
      if A == B then
        return s!"(bitrd (a1i (ibii (a1i itru) (a1i (! biid $ {A} $)))) {← eqvProp control positive guard wtru Q})"
    if let .app "iff" [A,B] := Q then
      if A == B then
        return s!"(bitr4d {← eqvProp control positive guard P wtru} (a1i (ibii (a1i itru) (a1i (! biid $ {A} $)))))"
  if P == control && Q == (if positive then wtru else wfal) then
    return s!"(syl (bi2i {if positive then "eqtru" else "eqfal"}) {guard})"
  if Q == control && P == (if positive then wtru else wfal) then
    return s!"(bicomd (syl (bi2i {if positive then "eqtru" else "eqfal"}) {guard}))"
  if P == wn control && Q == (if positive then wfal else wtru) then
    return s!"(syl (bi2i {if positive then "neqfal" else "eqtru"}) {guard})"
  if Q == wn control && P == (if positive then wfal else wtru) then
    return s!"(bicomd (syl (bi2i {if positive then "neqfal" else "eqtru"}) {guard}))"
  -- First substitute the known truth value structurally, then simplify the
  -- resulting connectives. This also handles a change of logical head, e.g.
  -- `(False <-> P)` to `not P`, rather than assuming matching heads.
  if rewriteControls then
    let value := if positive then wtru else wfal
    let P' := gReplace control value P
    if P' != P then
      let first ← eqvProp control positive guard P P' false
      let rest ← eqvProp control positive guard P' Q
      return if isClass P then s!"(eqstrd {first} {rest})" else s!"(bitrd {first} {rest})"
    let Q' := gReplace control value Q
    if Q' != Q then
      let first ← eqvProp control positive guard P Q'
      let rest ← eqvProp control positive guard Q Q' false
      return if isClass Q then s!"(eqstr4d {first} {rest})" else s!"(bitr4d {first} {rest})"
  if rewriteControls then
    if let some (P',e) := propStep P then
      return s!"(bitrd (a1i \{{e} : $ (iff {P} {P'}) $}) {← eqvProp control positive guard P' Q})"
    if let some (Q',e) := propStep Q then
      return s!"(bitr4d {← eqvProp control positive guard P Q'} (a1i \{{e} : $ (iff {Q} {Q'}) $}))"
    if let some P' ← unfoldDef P then return ← eqvProp control positive guard P' Q
    if let some Q' ← unfoldDef Q then return ← eqvProp control positive guard P Q'
    let (P',pe) ← logicalNormalize P true
    if P' != P then return s!"(bitrd (a1i {pe}) {← eqvProp control positive guard P' Q})"
    let (Q',qe) ← logicalNormalize Q true
    if Q' != Q then return s!"(bitr4d {← eqvProp control positive guard P Q'} (a1i {qe}))"
  match P,Q with
  | .app f [.var x,A], .app g [.var y,B] =>
    if f == g && ["al","ex","ab"].contains f then
      let B' := B.rename y x
      let e ← eqvProp control positive guard A B'
      let lemma := if f == "al" then "aleqd" else if f == "ex" then "exeqd" else "abeqd"
      let first := s!"(!! {lemma} {x} {e})"
      if x == y then return first
      let r ← eqv [] (.app f [.var x,B']) Q
      return if f == "ab" then s!"(eqstrd {first} (a1i (trud {r})))"
        else s!"(bitrd {first} (a1i (trud {r})))"
  | _,_ => pure ()
  match P,Q with
  | .app f as, .app g bs =>
    if f != g || as.length != bs.length then throwError "propositional congruence: {P} vs {Q}"
    let some lemma ← eqdForM f | throwError "propositional congruence has no rule for {f}"
    let d? := (← defRegistry.get).byName[f]?
    let mut ps := []
    for i in List.range as.length do
      let a := as[i]!; let b := bs[i]!
      let bound : Bool := match d? with
        | some d => d.params[i]?.map (·.2) == some "bnd"
        | none => false
      match bound with
      | true =>
        unless a == b do throwError "propositional congruence needs a bound-argument conversion: {P} vs {Q}"
      | false =>
        let native := ["wel","eq","wkp","wsng","wupr","sss","weqnt","wtgu","cv"].contains f
        ps := ps ++ [← if native && a == b then pure "eqidd" else eqvProp control positive guard a b]
    return s!"({← boundNames f as lemma} {" ".intercalate ps})"
  | _,_ => throwError "propositional congruence: {P} vs {Q}"

end

mutual
/-- A proof of `isset C`. -/
partial def issetPf (C : M) (w : String := "") : PM String := do
  match C with
  | .app "cv" [.var _] => return "cvset"
  -- a lowered definition: its body (mm0-rs unfolds it)
  | .app f as =>
    if let some d := (← defRegistry.get).byName[f]? then
      if f.startsWith "dc_" then
        let B := d.inst as
        let bodyPf ← issetPf B w
        let inner := s!"(! issetqi $ {C} $ $ {B} $ eqsid {bodyPf})"
        let qDummy := fun x => x.startsWith "q" && (x.drop 1).all Char.isDigit
        let qs := ((M.vars B).eraseDups.filter qDummy).filter fun x => !((M.vars C).contains x)
        if qs.isEmpty then return inner
        let c ← read
        let name := s!"{c.auxBase}_isset{(← c.aux.get).size}"
        -- User-named set variables may also start with F or p. Only entries
        -- in the schema context are class/proposition parameters.
        let sch := c.schemas.reverse.filter fun (_,v,_) => C.vars.contains v
        let schNames := sch.map (·.2.1)
        let schF := schNames.filter (·.startsWith "F")
        let schP := schNames.filter fun v => !v.startsWith "F"
        let nats := C.vars.eraseDups.filter fun v => !schNames.contains v && !qDummy v
        let boundNats := (binders C).eraseDups
        let regs := nats.filter fun v => !boundNats.contains v
        let dep := fun v => (sch.find? (·.2.1 == v)).bind (·.2.2)
        let depY := fun v => (dep v).getD (boundNats.headD "y")
        let regDecl := String.join (regs.map fun v => s!" ({v}: nat)")
        let schDecl := String.join (schF.map fun F => s!" ({F}: set{match dep F with | some y => s!" {y}" | none => ""})")
          ++ String.join (schP.map fun p => s!" ({p}: wff{match dep p with | some y => s!" {y}" | none => ""})")
        let schHyp := schF.filter fun F => (bodyPf.splitOn s!"h{F}").length > 1
        let hypDecl := String.join (schHyp.map fun F => s!" (h{F}: $ (al {depY F} (isset {F})) $)")
        let dum := s!" \{{" ".intercalate (qs ++ boundNats)}: nat}"
        c.aux.modify (·.push s!"theorem {name}{dum}{regDecl}{schDecl}{hypDecl}:\n  $ (isset {C}) $ =\n'{inner};")
        let hypArgs := schHyp.map fun F => s!"h{F}"
        return s!"(!! {name} {" ".intercalate (qs ++ boundNats ++ hypArgs)})"
    issetPfBase C w
  | _ => issetPfBase C w

partial def issetPfBase (C : M) (w : String := "") : PM String := do
  match C with
  | .app "nzc" [] => return "nzc_set"
  | .app "nsc" [A] => return s!"(ax_mp nsc_set {← issetPf A})"
  -- a schematic function's value: by its sethood hypothesis
  | .app "sbs" [.var t, .var y, .var F] => return s!"(! sbsset {y} {t} $ {F} $ h{F})"
  | .app "upc" [A, B] => return s!"(ax_mp (ax_mp upcsetc {← issetPf A}) {← issetPf B})"
  | .app "unc" [A] => return s!"(ax_mp uncsetc {← issetPf A})"
  | .app "gch" [_] => do
    let w' ← if w.isEmpty then freshP "w" else pure w
    return s!"(!! ax_gch1 {w'})"
  | .app "pwc" [A] => return s!"(ax_mp pwcsetc {← issetPf A})"
  | .app "ifc" [_, A, B] => return s!"(ax_mp (ax_mp ifcset {← issetPf A}) {← issetPf B})"
  | .app "imgc" [.var y, _, A] => return s!"(ax_mp (!! imgcset {y}) {← issetPf A})"
  | _ => throwError "isset: unsupported class {C}"

end

/-! ## Proofs -/

def naturalGuard (C : M) : M := wcel C (.app "nomc" [])

/-- Membership evidence from recorded guards, zero/successor closure, and
checked conditional branches. Lowered definitions are unfolded literally. -/
partial def natPf (C : M) : PM Pf := do
  let c ← read
  let guard := naturalGuard C
  if let some i := c.hyps.findIdx? (·.2 == guard) then
    return ⟨guard,proj (c.hyps.size - 1 - i)⟩
  match C with
  | .app "nzc" [] => return ⟨guard,"(a1i nomc_zero)"⟩
  | .app "nsc" [A] =>
    let h ← natPf A
    return ⟨guard,s!"(mpd {h.pf} (a1i (nomc_succ_class {← issetPf A})))"⟩
  | .app "ifc" [P,A,B] =>
    let ha ← natPf A
    let hb ← natPf B
    let pos := s!"(mpbird (wceleq1d (syl ifpos anr)) (anwl {ha.pf}))"
    let neg := s!"(mpbird (wceleq1d (syl ifneg anr)) (anwl {hb.pf}))"
    return ⟨guard,s!"(mpi (! em $ {P} $) (eord (exp {pos}) (exp {neg})))"⟩
  | _ =>
    if let some B ← unfoldDef C then
      let h ← natPf B
      return ⟨guard,h.pf⟩
    throwError "natural membership has no recorded guard or zero/successor/conditional proof: {C}"

/-- A theorem's binder, as lowered. -/
inductive BInfo where
  /-- a set: `A. x` in the statement -/
  | set (x : String)
  /-- a natural: `A. x (cv x ee. nomc -> ...)` -/
  | nat (x : String)
  /-- a hypothesis: `T ->` in the statement -/
  | hyp (T : M)
  /-- a schematic variable: `(p: wff y)`, `(F: set y)` or `(P: wff)` -/
  | schema (name : String) (isClass : Bool) (dep : Option String)
  deriving Inhabited

/-- Introduce a theorem's binders (after `V` and the instance) into the
context, as sets, hypotheses (pushed onto `G`) and schematic variables. -/
def introBinders (xs : List Expr) (acc : Array BInfo) (k : Array BInfo → PM α) : PM α := do
  match xs with
  | [] => k acc
  | x :: xs =>
    let t ← inferType x
    let id := x.fvarId!
    let n ← id.getUserName
    if ← isBool t then
      throwError "unsupported Bool binder {n}: source deep inductive semantics is required"
    else if ← isNat t then
      let nm ← freshP (baseName n)
      let guard := naturalGuard (cv nm)
      withReader (fun c => { c with sets := (id,nm) :: c.sets, hyps := c.hyps.push (id,guard) }) do
        introBinders xs (acc.push (.nat nm)) k
    else if ← isV t then
      let nm ← freshP (baseName n)
      withReader (fun c => { c with sets := (id, nm) :: c.sets }) do
        introBinders xs (acc.push (.set nm)) k
    else if t.isProp then
      let p ← freshP "P"
      withReader (fun c => { c with schemas := (id, p, none) :: c.schemas }) do
        introBinders xs (acc.push (.schema p false none)) k
    else if t.isForall && !(← Meta.isProp t) then
      forallTelescope t fun ys result => do
        for y in ys do
          if ← isBool (← inferType y) then
            throwError "unsupported Bool function domain in {n}: source deep inductive semantics is required"
        if ← isBool result then
          throwError "unsupported Bool function result in {n}: source deep inductive semantics is required"
      let .forallE _ _ cod _ := t | throwError "impossible"
      let isCls := !cod.isProp
      let p ← freshP (if isCls then "F" else "p")
      let y ← freshP "y"
      withReader (fun c => { c with schemas := (id, p, some y) :: c.schemas }) do
        introBinders xs (acc.push (.schema p isCls (some y))) k
    else
      let T ← lP t
      withReader (fun c => { c with hyps := c.hyps.push (id, T) }) do
        introBinders xs (acc.push (.hyp T)) k

/-- Wrap a statement (and its proof in context) with the binders, from the
inside out. -/
def wrapBinders (bs : Array BInfo) (stmt : M) (pf : String) : M × String :=
  bs.foldr (init := (stmt, pf)) fun b (s, p) => match b with
    | .set x => (wal x s, s!"(!! iald {x} {p})")
    | .nat x => (wal x (wi (naturalGuard (cv x)) s), s!"(!! iald {x} (exp {p}))")
    | .hyp T => (wi T s, s!"(exp {p})")
    | .schema .. => (s, p)

/-- The binder declarations of a theorem with statement `S`. -/
def declBinders (S : M) (bs : Array BInfo) : String :=
  let bnd := (binders S).eraseDups
  let b := if bnd.isEmpty then "" else s!" \{{" ".intercalate bnd}: nat}"
  let b := bs.foldl (init := b) fun acc bi => match bi with
    | .schema p cls dep =>
      if !cls && dep.isNone && !S.vars.contains p then acc else
        acc ++ s!" ({p}: {if cls then "set" else "wff"}{match dep with | some y => s!" {y}" | none => ""})"
    | _ => acc
  -- a function on `V` is set-valued: `(hF: $ A. y isset F $)`
  bs.foldl (init := b) fun acc bi => match bi with
    | .schema p true (some y) => acc ++ s!" (h{p}: $ (al {y} (isset {p})) $)"
    | _ => acc

/-- The lowered (schematic) statement of a con-leche theorem whose type, at our
`V` and instance, is `ty`, with its binders. -/
def schemaStmt (ty : Expr) : PM (M × Array BInfo) := do
  -- lowered exactly as the theorem's own declaration was (an empty cache), so
  -- the bound variables line up with its binder list
  let cache ← IO.mkRef {}
  withReader (fun c => { c with cache }) <| forallTelescope ty fun xs body => do
    introBinders xs.toList #[] fun bs => do
      let P ← lP body
      return ((wrapBinders bs P "").1, bs)

/-- Turn a proof of `G -> P` into one of `G -> Q`, for `Q` equal to `P` up to
renaming bound variables (or `~a` against `a -> F.`). -/
def coerce (p : Pf) (Q : M) : PM Pf := do
  if p.stmt == Q then return p
  match p.stmt, Q with
  | .app "im" [a, f], .app "not" [b] =>
    if f == wfal then
      let p' := { stmt := wn a, pf := s!"(sylib imfal {p.pf})" }
      if a == b then return p'
      return { stmt := Q, pf := s!"(mpbid (a1i (trud {← eqv [] (wn a) Q})) {p'.pf})" }
  | .app "not" [a], .app "im" [b, f] =>
    if f == wfal then
      let p' := { stmt := wi a wfal, pf := s!"(sylibr imfal {p.pf})" }
      if a == b then return p'
      return { stmt := Q, pf := s!"(mpbid (a1i (trud {← eqv [] (wi a wfal) Q})) {p'.pf})" }
  | _, _ => pure ()
  -- the same up to renaming
  let e ← eqv [] p.stmt Q
  return { stmt := Q, pf := s!"(mpbid (a1i (trud {e})) {p.pf})" }

/-- Expose the logical head consumed by a proof eliminator, with a checked
conversion for substitutions and folded propositional definitions. -/
partial def exposePf (p : Pf) : PM Pf := do
  if let some (Q,e) ← sbStep p.stmt then
    return ← exposePf ⟨Q,s!"(sylib {e} {p.pf})"⟩
  if let some Q ← unfoldDef p.stmt then
    return ← exposePf (← coerce p Q)
  return p

/-- con-leche theorems whose MM0 proofs are written by hand in
`settheory/bridge.mm1` (under their lowered statement), not lowered. -/
def handPorted : List Name := [`ConLeche.SetTheory.empty_exists]

/-- The MM0 name of a con-leche theorem. -/
def mm0Name (c : Name) : String :=
  "cl_" ++ ((c.toString.replace "ConLeche.SetTheory." "").replace "." "_")

/-- Replace the token `x` by `y` in a proof text (not as a substring of a longer name). -/
def renameTok (s x y : String) : String := Id.run do
  let xs := s.toList
  let mut out : List Char := []
  let mut i := 0
  let n := xs.length
  let xcs := x.toList
  while i < n do
    let okStart := i == 0 || !xs[i - 1]!.isAlphanum
    let chunk := (xs.drop i).take xcs.length
    let same := chunk == xcs
    if okStart && same then
      let j := i + xcs.length
      let okEnd := j == n || !xs[j]!.isAlphanum
      if okEnd then
        out := out ++ y.toList
        i := j
      else
        out := out ++ [xs[i]!]
        i := i + 1
    else
      out := out ++ [xs[i]!]
      i := i + 1
  return String.ofList out

/-- Rename fresh citation binders to use-site variables, walking `focus` ahead
of `p.stmt` so a hypothesis argument is not treated as the next set. -/
partial def alignCiteGo (p : Pf) (focus : M) (args : List Expr) (avoid : List String) : PM Pf := do
  match args, focus with
  | a :: as, .app "al" [.var x, P] =>
    let natArg ← isNat (← inferType a)
    if natArg || (← isV (← inferType a)) then
      let next := if natArg then match P with
        | .app "im" [guard,B] => if guard == naturalGuard (cv x) then B else P
        | _ => P
        else P
      match ← lC a with
      | .app "cv" [.var y] =>
        if x != y && !((binders p.stmt).contains y) && !avoid.contains y then
          alignCiteGo { stmt := p.stmt.rename x y, pf := renameTok p.pf x y } (next.rename x y) as avoid
        else
          alignCiteGo p next as avoid
      | _ => return p
    else
      return p
  | _ :: as, .app "im" [_, B] => alignCiteGo p B as avoid
  | _, _ => return p

/-- A cited statement is lowered with fresh names. If an argument is a variable
already in scope, use that name, so the citation does not mention a dummy the
caller never bound. -/
partial def alignCite (p : Pf) (args : List Expr) (avoid : List String := []) : PM Pf :=
  alignCiteGo p p.stmt args avoid

/-- Project `wtgu u` onto a conjunct, in the class form the rest of the
lowering uses (`cv` membership, quantifiers outside the implications). -/
def wtguProj (left : Bool) (p : Pf) (u : String) : PM Pf := do
  let y ← freshP "y"; let z ← freshP "z"; let w ← freshP "w"; let q ← freshP "p"
  let mem (a b : String) : M := wcel (cv a) (cv b)
  let sub (a b : String) : M := wal w (wi (mem w a) (mem w b))
  let c1 := wal y (wal z (wi (mem y u) (wi (mem z y) (mem z u))))
  let c2 := wal y (wal z (wi (mem y u) (wi (sub z y) (mem z u))))
  let c3 := wal y (wi (mem y u) (wex q (wa (mem q u) (wal z (wi (sub z y) (mem z q))))))
  let c4 := wal y (wi (sub y u) (wo (.app "weqnt" [.var y, .var u]) (mem y u)))
  let conv1 := s!"(!! wtgu_c1 {y} {z})"
  let conv2 := s!"(!! wtgu_c2 {y} {z} {w})"
  let conv3 := s!"(!! wtgu_c3 {y} {z} {q} {w})"
  let conv4 := s!"(!! wtgu_c4 {y} {w})"
  let convR := s!"(iand {conv2} (iand {conv3} {conv4}))"
  if left then
    return { stmt := c1, pf := s!"(syl {conv1} {p.pf})" }
  else
    return { stmt := wa c2 (wa c3 c4), pf := s!"(syl {convR} {p.pf})" }

-- Proof combinators for opening an encoded function existential. These build
-- deductions from the five graph clauses; none installs a bijection hypothesis
-- until its MM0 proof has been constructed.
def gWel (x y : String) : M := .app "wel" [.var x, .var y]
def gKp (x y p : String) : M := .app "wkp" [.var x, .var y, .var p]
def gEq (x y : String) : M := .app "eq" [.var x, .var y]
def gAls (xs : List String) (P : M) : M := xs.foldr wal P
def gIms (ps : List M) (P : M) : M := ps.foldr wi P
def gShape (G S U p z w : String) : M :=
  wal p (wi (gWel p G) (wex z (wex w (wa (wa (gWel z S) (gWel w U)) (gKp z w p)))))
def gFun (G z w v p q : String) : M :=
  gAls [z,w,v,p,q] (gIms [gWel p G, gWel q G, gKp z w p, gKp z v q] (gEq w v))
def gInj (G z a w p q : String) : M :=
  gAls [z,a,w,p,q] (gIms [gWel p G, gWel q G, gKp z w p, gKp a w q] (gEq z a))
def gLift (p : Pf) (n : Nat := 1) : Pf :=
  { p with pf := (List.range n).foldl (fun s _ => s!"(anwl {s})") p.pf }
def gAssume (P : M) : Pf := ⟨P, "anr"⟩
def gAnd (p q : Pf) : Pf := ⟨wa p.stmt q.stmt, s!"(iand {p.pf} {q.pf})"⟩
def gAll (x : String) (p : Pf) : Pf := ⟨wal x p.stmt, s!"(!! iald {x} {p.pf})"⟩
def gImp (A : M) (p : Pf) : Pf := ⟨wi A p.stmt, s!"(exp {p.pf})"⟩
def gLeft (p : Pf) : PM Pf := do
  let .app "an" [A,_] := p.stmt | throwError "graph: expected conjunction"
  return ⟨A, s!"(syl anl {p.pf})"⟩
def gRight (p : Pf) : PM Pf := do
  let .app "an" [_,A] := p.stmt | throwError "graph: expected conjunction"
  return ⟨A, s!"(syl anr {p.pf})"⟩
def gMp (p h : Pf) : PM Pf := do
  let .app "im" [A,B] := p.stmt | throwError "graph: expected implication {p.stmt}"
  let h ← coerce h A
  return ⟨B, s!"(mpd {h.pf} {p.pf})"⟩
def gInst (p : Pf) (t : String) : PM Pf := do
  let .app "al" [.var x,P] := p.stmt | throwError "graph: expected universal {p.stmt}"
  if x == t then return ⟨P, s!"(syl (!! eal {x}) {p.pf})"⟩
  let Q := P.subst x (cv t)
  return ⟨Q, s!"(syl (!! eale {x} {← eqv [(x,cv t,"cveq")] P Q}) {p.pf})"⟩
def gInsts (p : Pf) (ts : List String) : PM Pf := ts.foldlM gInst p
def gNative (p : Pf) : PM Pf := do
  let .app "wcel" [.app "cv" [.var x], .app "cv" [.var S]] := p.stmt
    | throwError "graph: expected variable membership {p.stmt}"
  return ⟨gWel x S, s!"(sylib cvelcv {p.pf})"⟩
def gPairBody (G t w p : String) : M := wa (gWel p G) (gKp t w p)
def gFibre (G t v q : String) : M :=
  .app "gch" [.app "ab" [.var v, wex q (gPairBody G t v q)]]
def gTotal (c2 hx : Pf) (G t w p : String) : PM Pf := do
  coerce (← gMp (← gInst c2 t) hx) (wex w (wex p (gPairBody G t w p)))
def gEvalEq (c3 hp hk : Pf) (G t w p : String) (E : M) : PM Pf := do
  let z ← freshP "z"; let v ← freshP "v"; let q ← freshP "q"
  let c3 ← coerce c3 (gFun G z w v p q)
  coerce ⟨wceq (cv w) (gFibre G t v q),
    s!"(!! graph_eval_eqd {z} {w} {v} {p} {q} {hp.pf} {hk.pf} {c3.pf})"⟩ (wceq (cv w) E)
def gShapeMem (source : Bool) (c1 hp hk : Pf) (G S U t w _p : String) : PM Pf := do
  let a ← freshP "a"; let b ← freshP "b"; let c ← freshP "c"
  let c1 ← coerce c1 (gShape G S U a b c)
  return ⟨if source then gWel t S else gWel w U,
    s!"(!! {if source then "graph_source_ind" else "graph_value_ind"} {a} {b} {c} {hk.pf} {hp.pf} {c1.pf})"⟩
def gExistsPair (major minor : Pf) (w p : String) : PM Pf := do
  return ⟨minor.stmt, s!"(mpd {major.pf} (!! eexd {w} (!! eexd {p} (exp {minor.pf}))))"⟩
def gInto (cs : Array Pf) (G S U : String) (T : M) : PM Pf := do
  let .app "al" [.var x, .app "im" [hx, .app "wcel" [E,_]]] := T
    | throwError "graph into shape: {T}"
  let w ← freshP "w"; let p ← freshP "p"
  let major ← gTotal (gLift cs[1]!) (← gNative (gAssume hx)) G x w p
  let pair := gAssume (gPairBody G x w p)
  let hp ← gLeft pair; let hk ← gRight pair
  let ee ← gEvalEq (gLift cs[2]! 2) hp hk G x w p E
  let mem ← gShapeMem false (gLift cs[0]! 2) hp hk G S U x w p
  let leaf : Pf := ⟨wcel E (cv U),
    s!"(mpbid (wceleqd {ee.pf} eqsidd) (sylibr cvelcv {mem.pf}))"⟩
  coerce (gAll x (gImp hx (← gExistsPair major leaf w p))) T
def gInjective (cs : Array Pf) (G _S : String) (T : M) : PM Pf := do
  let .app "al" [.var x, .app "al" [.var y,
    .app "im" [hx, .app "im" [hy, .app "im" [he, target]]]]] := T
    | throwError "graph injectivity shape: {T}"
  let .app "eqs" [Ex,Ey] := he | throwError "graph: expected evaluation equality"
  let w ← freshP "w"; let p ← freshP "p"
  let v ← freshP "w"; let q ← freshP "p"
  let majorX ← gTotal (gLift cs[1]! 3) (← gNative (gLift (gAssume hx) 2)) G x w p
  let majorY ← gTotal (gLift cs[1]! 4) (← gNative (gLift (gAssume hy) 2)) G y v q
  let px := gLift (gAssume (gPairBody G x w p))
  let py := gAssume (gPairBody G y v q)
  let hp ← gLeft px; let hk ← gRight px
  let hq ← gLeft py; let hl ← gRight py
  let ex ← gEvalEq (gLift cs[2]! 5) hp hk G x w p Ex
  let ey ← gEvalEq (gLift cs[2]! 5) hq hl G y v q Ey
  let eq := s!"(syl cvinj (eqstrd (eqstrd {ex.pf} {(gLift (gAssume he) 2).pf}) (eqscomd {ey.pf})))"
  let hl' : Pf := ⟨gKp y w q, s!"(mpbid (wkpeqd eqidd (eqcomd {eq}) eqidd) {hl.pf})"⟩
  let pi ← gInsts (gLift cs[3]! 5) [x,y,w,p,q]
  let leaf ← gMp (← gMp (← gMp (← gMp pi hp) hq) hk) hl'
  let leaf : Pf := ⟨target,s!"(cveqd {leaf.pf})"⟩
  let r ← gExistsPair majorY leaf v q
  let r ← gExistsPair majorX r w p
  coerce (gAll x (gAll y (gImp hx (gImp hy (gImp he r))))) T
def gSurjective (cs : Array Pf) (G S U : String) (T : M) : PM Pf := do
  let .app "al" [.var u, .app "im" [hu, .app "ex" [.var x, .app "an" [hx, .app "eqs" [E,_]]]]] := T
    | throwError "graph surjectivity shape: {T}"
  let p ← freshP "p"
  let major ← gMp (← gInst (gLift cs[4]!) u) (← gNative (gAssume hu))
  let major ← coerce major (wex x (wex p (gPairBody G x u p)))
  let pair := gAssume (gPairBody G x u p)
  let hp ← gLeft pair; let hk ← gRight pair
  let mem ← gShapeMem true (gLift cs[0]! 2) hp hk G S U x u p
  let eq ← gEvalEq (gLift cs[2]! 2) hp hk G x u p E
  let leaf : Pf := ⟨wa hx (wceq E (cv u)), s!"(iand (sylibr cvelcv {mem.pf}) (eqscomd {eq.pf}))"⟩
  let r : Pf := ⟨major.stmt, major.pf⟩
  let out : Pf := ⟨wex x leaf.stmt,
    s!"(mpd {r.pf} (!! eximd {x} (!! eexd {p} (exp {leaf.pf}))))"⟩
  coerce (gAll u (gImp hu out)) T
def gSave (H : M) (p : Pf) : PM Pf := do
  let c ← read
  let vars := (H.vars ++ p.stmt.vars).eraseDups
  let sch := c.schemas.reverse.filter fun (_,v,_) => vars.contains v
  let schNames := sch.map (·.2.1)
  let deps := sch.filterMap (·.2.2)
  let bs := (vars.filter (!schNames.contains ·) ++ deps).eraseDups
  let decls := String.join (sch.map fun (_,v,y) =>
    s!" ({v}: {if v.startsWith "F" then "set" else "wff"}{match y with | some y => s!" {y}" | none => ""})")
  let name := s!"{c.auxBase}_graph{(← c.aux.get).size}"
  let bnd := s!" \{{" ".intercalate bs}: nat}"
  c.aux.modify (·.push s!"theorem {name}{bnd}{decls}:\n  $ {wi H p.stmt} $ =\n'{p.pf};")
  return ⟨p.stmt,s!"(!! {name} {" ".intercalate bs})"⟩
def gFunctionLaws (cs : Array Pf) (G S U : String) (H T : M) : PM Pf := do
  let .app "an" [A,.app "an" [B,C]] := T | throwError "graph: function laws are not a triple"
  let into ← gSave H (← gInto cs G S U A)
  let inj ← gSave H (← gInjective cs G S B)
  let surj ← gSave H (← gSurjective cs G S U C)
  return gAnd into (gAnd inj surj)
mutual
/-- A bound proposition value needs its recorded universe guard. A formula
is represented by its source truthVal, whose typing has a source proof. -/
partial def propGuardPf (proposition : Expr) : PM Pf := do
  let C ← lC proposition
  let guard ← propGuard C
  let ctx ← read
  if let some i := ctx.hyps.findIdx? (·.2 == guard) then
    return ⟨guard,proj (ctx.hyps.size - 1 - i)⟩
  if C matches .app "cv" _ then
    throwError "proposition value has no recorded universe guard: {C}"
  let some inst := ctx.setTheory | throwError "source SetTheory instance unavailable for Prop typing"
  let proof ← mkAppOptM `ConLeche.SetTheory.truthVal_mem_univZero
    #[some ctx.V,some inst,some proposition]
  coerce (← lPf proof) guard

/-- Instantiate a proof of `G -> A. x P` at the term `t : V`. -/
partial def inst (p : Pf) (x : String) (P : M) (t : Expr) : PM Pf := do
  try
    let r ← inst' p x P t
    if (← inferType t).isProp then
      let C ← lC t
      let .app "im" [guard,B] := r.stmt
        | throwError "proposition quantifier has no universe guard: {r.stmt}"
      unless guard == (← propGuard C) do throwError "unexpected proposition guard: {guard}"
      let h ← propGuardPf t
      return ⟨B,s!"(mpd {h.pf} {r.pf})"⟩
    if ← isNat (← inferType t) then
      let C ← lC t
      let .app "im" [guard,B] := r.stmt
        | throwError "natural quantifier has no membership guard: {r.stmt}"
      unless guard == naturalGuard C do throwError "unexpected natural guard: {guard}"
      let h ← natPf C
      return ⟨B,s!"(mpd {h.pf} {r.pf})"⟩
    return r
  catch ex => throwError "instantiating {x} in {P}: {ex.toMessageData}"

partial def inst' (p : Pf) (x : String) (P : M) (t : Expr) : PM Pf := do
  let p := { p with pf := s!"\{{p.pf} : $ {wi (← read).G p.stmt} $}" }
  let C ← lC t
  match C with
  | .app "cv" [.var y] =>
    -- `eale` needs its binder disjoint from the target. Instantiating at the
    -- binder itself is `eal` (`A. x P -> P`); the substitution proof would be
    -- `x = x` and would mention `x` in `c`.
    if x == y then
      return { stmt := P, pf := s!"(syl (!! eal {x}) {p.pf})" }
    let e ← eqv [(x, C, "cveq")] P (P.subst x C)
    return { stmt := P.subst x C, pf := s!"(syl (!! eale {x} {e}) {p.pf})" }
  | _ =>
    let w ← freshP "w"
    let Pw := P.subst x (cv w)
    let ew ← eqv [(x, cv w, "cveq")] P Pw
    let hw := s!"\{id : $ (im (eqs (cv {w}) {C}) (eqs (cv {w}) {C})) $}"
    let e2 ← eqv [(w, C, hw)] Pw (P.subst x C)
    let step := s!"(mpbid (anwr {e2}) (anwl (syl (!! eale {x} {ew}) {p.pf})))"
    return { stmt := P.subst x C, pf := s!"(mpi {← issetPf C w} (!! eexda {w} {step}))" }

/-- Apply a lowered proof to Lean arguments. -/
partial def applyArgs (p : Pf) (args : List Expr) : PM Pf := do
  match args with
  | [] => return p
  | a :: as =>
    if ← isBool (← inferType a) then
      throwError "unsupported Bool proof argument: source deep inductive semantics is required"
    let p ← exposePf p
    match p.stmt with
    | .app "al" [.var x, P] => applyArgs (← inst p x P a) as
    | .app "im" [A, B] =>
      let pa ← coerce (← lPf a) A
      applyArgs { stmt := B, pf := s!"(mpd {pa.pf} {p.pf})" } as
    | .app "not" [A] =>
      let pa ← coerce (← lPf a) A
      applyArgs { stmt := wfal, pf := s!"(sylc absurd {p.pf} {pa.pf})" } as
    | s => throwError "cannot apply a proof of {s} to {a}"

/-- Lower the minor premise `fun (a : V) (h : P a) => b` of an `∃`
elimination, given the major premise's proof of `G -> E. x P`. -/
partial def existsGraphElim (major : Pf) (minor : Expr)
    (sourceEq : Option (String × M × Pf) := none) : PM Pf := do
  if let .app "weqnt" [.var S, .var U] := major.stmt then
    return ← lambdaTelescope minor fun ys body => do
      let #[f,h] := ys | throwError "graph existential minor premise: {minor}"
      let .forallE _ dom cod _ := (← whnf (← inferType f))
        | throwError "graph existential witness is not a function"
      unless (← isV dom) && (← isV cod) do
        throwError "graph existential witness is not V → V"
      let G ← freshP "B"
      let p ← freshP "p"; let q ← freshP "q"
      let z ← freshP "z"; let a ← freshP "z"
      let w ← freshP "w"; let v ← freshP "w"
      let c1 := gShape G S U p z w
      let c2 := wal z (wi (gWel z S) (wex w (wex p (gPairBody G z w p))))
      let c3 := gFun G z w v p q
      let c4 := gInj G z a w p q
      let c5 := wal w (wi (gWel w U) (wex z (wex p (gPairBody G z w p))))
      let B := wa (wa (wa (wa c1 c2) c3) c4) c5
      let bp := gAssume B
      let b4 ← gLeft bp; let b3 ← gLeft b4; let b2 ← gLeft b3
      let cs := #[← gLeft b2, ← gRight b2, ← gRight b3, ← gRight b4, ← gRight bp]
      let cache ← IO.mkRef {}
      withReader (fun c => { c with graphFunctions := (f.fvarId!,G) :: c.graphFunctions, cache }) do
        let T ← lP (← inferType h)
        let T0 := match sourceEq with
          | some (x,C,_) => gReplace C (cv x) T
          | none => T
        let laws ← gFunctionLaws cs G S U (wa (← read).G B) T0
        let laws ← match sourceEq with
          | some (x,C,hx) => do
            let e ← eqvCong (cv x) C (gLift hx).pf T0 T
            pure { stmt := T, pf := s!"(mpbid {e} {laws.pf})" }
          | none => pure laws
        let r ← withReader (fun c => { c with hyps := c.hyps.push (h.fvarId!,T) }) (lPf body)
        let opened := s!"(syl (bi1i (!! df_weqnt {G} {p} {q} {z} {a} {w} {v})) {major.pf})"
        let step := s!"(mpd {laws.pf} (anwl (exp {r.pf})))"
        return ⟨r.stmt,s!"(mpd {opened} (!! eexda {G} {step}))"⟩
  throwError "graph existential is not a native equinumerosity: {major.stmt}"

partial def existsElim (major : Pf) (minor : Expr) : PM Pf := do
  if major.stmt matches .app "weqnt" _ then return ← existsGraphElim major minor
  if let .app "sbc" [.var y,C,P] := major.stmt then
    if P matches .app "weqnt" _ then
      let x ← freshP "s"
      let Q := wa (wceq (cv y) C) P
      let Qx := Q.rename y x
      let ren ← eqv [(y,cv x,"cveq")] Q Qx
      let opened := s!"(sylib (!! cbvex {y} {x} {ren}) (sylib (!! sbcex {y}) {major.pf}))"
      return ← withLocalDeclD `graphSource (mkConst ``True) fun hsrc => do
        let r ← withReader (fun c => { c with hyps := c.hyps.push (hsrc.fvarId!,Qx) }) do
          let hq := gAssume Qx
          existsGraphElim (← gRight hq) minor (some (x,C,← gLeft hq))
        return ⟨r.stmt,s!"(mpd {opened} (!! eexda {x} {r.pf}))"⟩
  let .app "ex" [.var x, P] := major.stmt | throwError "∃-elimination of {major.stmt}"
  lambdaTelescope minor fun ys body => do
    let #[a, h] := ys | throwError "∃-elimination minor premise: {minor}"
    let y ← freshP (baseName (← a.fvarId!.getUserName))
    let T := P.rename x y
    if (← inferType a).isProp then
      let .app "an" [guard,R] := T | throwError "proposition existential has no universe conjunct"
      unless guard == (← propGuard (cv y)) do throwError "unexpected proposition existential guard"
      let r ← withReader (fun c => { c with propValues := (a.fvarId!,y) :: c.propValues, hyps := c.hyps.push (a.fvarId!,guard) |>.push (h.fvarId!,R) }) (lPf body)
      let ren ← eqv [(x,cv y,"cveq")] P T
      let opened := s!"(sylib (!! cbvex {x} {y} {ren}) {major.pf})"
      return ⟨r.stmt,s!"(mpd {opened} (!! eexda {y} (sylbir anass {r.pf})))"⟩
    if ← isNat (← inferType a) then
      let .app "an" [guard,R] := T | throwError "natural existential has no membership conjunct"
      unless guard == naturalGuard (cv y) do throwError "unexpected natural existential guard"
      let r ← withReader (fun c => { c with sets := (a.fvarId!,y) :: c.sets, hyps := c.hyps.push (a.fvarId!,guard) |>.push (h.fvarId!,R) }) (lPf body)
      let ren ← eqv [(x,cv y,"cveq")] P T
      let opened := s!"(sylib (!! cbvex {x} {y} {ren}) {major.pf})"
      return ⟨r.stmt,s!"(mpd {opened} (!! eexda {y} (sylbir anass {r.pf})))"⟩
    withReader (fun c => { c with sets := (a.fvarId!, y) :: c.sets, hyps := c.hyps.push (h.fvarId!, T) }) do
      let r ← lPf body
      let ren ← eqv [(x, cv y, "cveq")] P T
      let major' := s!"(sylib (!! cbvex {x} {y} {ren}) {major.pf})"
      return { stmt := r.stmt, pf := s!"(mpd {major'} (!! eexda {y} {r.pf}))" }

/-- Lower a case of an `∧`/`∨` elimination, `fun (h₁ : A) … => b`, with the
hypotheses' statements given. -/
partial def withHyps (minor : Expr) (ts : List M) (k : Pf → PM Pf) : PM Pf := do
  lambdaTelescope minor fun hs body => do
    unless hs.size == ts.length do throwError "elimination case: {minor}"
    withReader (fun c => { c with hyps := c.hyps ++ (hs.map (·.fvarId!)).zip ts.toArray }) do
      k (← lPf body)

/-- Apply the checked schema to `G -> P`, so assumptions in the current
context are preserved rather than treated as closed induction premises. -/
partial def natInductionProof (n : String) (P : M) (base step : Pf)
    (t : Expr) (target : M) : PM Pf := do
  unless ← natPreludeAvailable.get do
    throwError "Nat induction requires emitted settheory/nat-prelude.mm1 and its bootstrap proofs"
  let G := (← read).G
  let m ← freshP "i"
  let zero : M := .app "nzc" []
  let succ : M := .app "nsc" [cv m]
  let Q := wi G P
  let Pzero := P.subst n zero
  let Pm := P.subst n (cv m)
  let Ps := P.subst n succ
  let base ← coerce base Pzero
  let ez ← eqv [(n,zero,"id")] Q (wi G Pzero)
  let baseClosed := s!"(mpbir (!! sbceval {n} nzc_set {ez}) {base.pf})"
  let ev ← eqv [(n,cv m,"cveq")] Q (wi G Pm)
  let es ← eqv [(n,succ,"id")] Q (wi G Ps)
  let varEq := s!"(!! sbe {n} {ev})"
  let succEq := s!"(!! sbceval {n} (ax_mp nsc_set cvset) {es})"
  let step ← coerce (← gInst step m) (wi (naturalGuard (cv m)) (wi Pm Ps))
  let stepClosed := s!"(!! ax_gen {m} (syl6 (bi2i {succEq}) (syl5 (bi1i {varEq}) (a2d (com12 {step.pf})))))"
  let induction := s!"(!! nat_induction {n} {m} \{{baseClosed} : $ (sbc {n} nzc {Q}) $} {stepClosed})"
  let body := wi (naturalGuard (cv m)) (.app "sb" [.var m,.var n,Q])
  let all : Pf := ⟨wal m body,s!"(a1i {induction})"⟩
  let r ← inst all m body t
  let C ← lC t
  let resultEq ← match C with
    | .app "cv" [.var _] => do
      let e ← eqv [(n,C,"cveq")] Q (wi G target)
      pure s!"(!! sbe {n} {e})"
    | _ => do
      let e ← eqv [(n,C,"id")] Q (wi G target)
      pure s!"(!! sbceval {n} {← issetPf C} {e})"
  return ⟨target,s!"(mpd id (sylib {resultEq} {r.pf}))"⟩

partial def natRecProof (motive zero succ t e : Expr) : PM Pf :=
  withLocalDeclD `naturalIndex (mkConst ``Nat) fun x => do
    let proposition := (mkApp motive x).headBeta
    unless ← Meta.isProp proposition do throwError "Nat.rec supports Prop motives only"
    let n ← freshP "n"
    let P ← withReader (fun c => { c with sets := (x.fvarId!,n) :: c.sets }) (lP proposition)
    let target ← lP (← inferType e)
    natInductionProof n P (← lPf zero) (← lPf succ) t target

/-- Closed truth through universal and implication binders. -/
partial def closedTruthProof (P : M) : PM String := do
  match P with
  | .app "tru" [] => return "itru"
  | .app "im" [_,Q] => return s!"(a1i {← closedTruthProof Q})"
  | .app "al" [.var x,Q] => return s!"(!! ax_gen {x} {← closedTruthProof Q})"
  | .app "an" [A,B] => return s!"(iand {← closedTruthProof A} {← closedTruthProof B})"
  | _ => throwError "not a universally true formula: {P}"

partial def lPf (e : Expr) : PM Pf := withIncRecDepth do
  let n0 ← get
  let r ← lPfRaw e
  if (← get) - n0 < 8 && !(← read).debugSplit then return r
  let c ← read
  let G := c.G
  let vars := (G.vars ++ r.stmt.vars).eraseDups
  -- the bound variables this subproof would bring into the theorem: its own
  -- (fresh names in the proof text) and those of `G` and `P`
  if (pfNames r.pf ++ vars).eraseDups.length < 36 &&
      !(c.debugSplit && r.pf.length > 180) then return r
  -- too many: prove `G -> P` as its own theorem and cite it
  let sch := c.schemas.filter fun (_, p, _) => vars.contains p
  let schNames := sch.map (·.2.1)
  let deps := sch.filterMap (·.2.2)
  let bound := (vars.filter (!schNames.contains ·) ++ deps).eraseDups
  let decls := sch.reverse.map fun (_, p, dep) => match dep with
    | some y => s!" ({p}: {if p.startsWith "F" then "set" else "wff"} {y})"
    | none => s!" ({p}: wff)"
  let hyps := sch.reverse.filterMap fun (_, p, dep) => match dep with
    | some y => if p.startsWith "F" && (r.pf.splitOn s!"h{p}").length > 1 then
        some (s!" (h{p}: $ (al {y} (isset {p})) $)", s!"h{p}") else none
    | none => none
  let name := s!"{c.auxBase}_aux{(← c.aux.get).size}"
  let bnd := if bound.isEmpty then "" else s!" \{{" ".intercalate bound}: nat}"
  c.aux.modify (·.push s!"theorem {name}{bnd}{String.join decls}{String.join (hyps.map (·.1))}:\n  $ {wi G r.stmt} $ =\n'{r.pf};")
  let args := bound ++ hyps.map (·.2)
  return { stmt := r.stmt, pf := s!"(!! {name} {" ".intercalate args})" }

partial def lPfRaw (e : Expr) : PM Pf := do
  let e := (← instantiateMVars e).headBeta
  match e with
  | .mdata _ b => lPf b
  | .letE _ _ v b _ => lPf (b.instantiate1 v)
  | .fvar id =>
    let c ← read
    match c.hyps.findIdx? (·.1 == id) with
    | some i => return { stmt := c.hyps[i]!.2, pf := proj (c.hyps.size - 1 - i) }
    | none => throwError "unknown hypothesis {e}"
  | .lam n ty body bi =>
    if ty.isProp then
      withLocalDecl n bi ty fun P => do
        let p ← freshP "prop"
        let guard ← propGuard (cv p)
        withReader (fun c => { c with propValues := (P.fvarId!,p) :: c.propValues, hyps := c.hyps.push (P.fvarId!,guard) }) do
          let result ← lPf (body.instantiate1 P)
          return ⟨wal p (wi guard result.stmt),s!"(!! iald {p} (exp {result.pf}))"⟩
    else if ← isBool ty then
      throwError "unsupported Bool proof lambda: source deep inductive semantics is required"
    else if ← isNat ty then
      withLocalDecl n bi ty fun x => do
        let nm ← freshP (baseName n)
        let guard := naturalGuard (cv nm)
        withReader (fun c => { c with sets := (x.fvarId!,nm) :: c.sets, hyps := c.hyps.push (x.fvarId!,guard) }) do
          let r ← lPf (body.instantiate1 x)
          return ⟨wal nm (wi guard r.stmt),s!"(!! iald {nm} (exp {r.pf}))"⟩
    else if ← isV ty then
      withLocalDecl n bi ty fun x => do
        let nm ← freshP (baseName n)
        withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
          let r ← lPf (body.instantiate1 x)
          return { stmt := wal nm r.stmt, pf := s!"(!! iald {nm} {r.pf})" }
    else
      let T ← lP ty
      withLocalDecl n bi ty fun h => do
        withReader (fun c => { c with hyps := c.hyps.push (h.fvarId!, T) }) do
          let r ← lPf (body.instantiate1 h)
          -- `fun h => (… : False)` proves a negation
          if r.stmt == wfal then
            return { stmt := wn T, pf := s!"(sylib imfal (exp {r.pf}))" }
          return { stmt := wi T r.stmt, pf := s!"(exp {r.pf})" }
  | .proj ``And i h =>
    let ph ← exposePf (← lPf h)
    let .app "an" [a, b] := ph.stmt | throwError "projection of {ph.stmt}"
    return if i == 0 then { stmt := a, pf := s!"(syl anl {ph.pf})" }
      else { stmt := b, pf := s!"(syl anr {ph.pf})" }
  | .proj ``Iff i h =>
    let ph ← lPf h
    let .app "iff" [a, b] := ph.stmt | throwError "projection of {ph.stmt}"
    return if i == 0 then { stmt := wi a b, pf := s!"(syl bi1 {ph.pf})" }
      else { stmt := wi b a, pf := s!"(syl bi2 {ph.pf})" }
  | _ =>
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const c _ => lConst c args e
  | _ => applyArgs (← lPf fn) args.toList

/-- A constant applied to arguments. -/
partial def lConst (c : Name) (args : Array Expr) (e : Expr) : PM Pf := do
  if (`Bool).isPrefixOf c || c == ``Decidable.decide.congr_simp ||
      [``decide_true, ``decide_false, ``decide_eq_true_eq, ``decide_eq_false_iff_not,
        ``decide_eq_true, ``decide_eq_false, ``of_decide_eq_true, ``of_decide_eq_false].contains c then
    throwError "unsupported Bool/decide proof constant {c}: source deep inductive semantics is required"
  -- over-applied eliminators (the motive is a function type): split at the arity
  let arity : Option Nat := match c with
    | ``Eq.ndrec | ``Eq.rec | ``Or.casesOn | ``Or.elim | ``Exists.casesOn | ``Exists.elim
    | ``And.casesOn | ``Eq.mpr | ``Eq.mp | ``False.elim | ``absurd | ``id | ``Iff.mp | ``Iff.mpr
    | ``And.left | ``And.right
    | ``Classical.choose_spec | ``Nat.rec => some (match c with
      | ``Eq.ndrec | ``Eq.rec | ``Or.casesOn | ``Or.elim => 6
      | ``Exists.casesOn | ``Exists.elim | ``And.casesOn => 5
      | ``Eq.mpr | ``Eq.mp | ``absurd | ``Iff.mp | ``Iff.mpr => 4
      | ``And.left | ``And.right => 3
      | ``Classical.choose_spec => 3
      | ``Nat.rec => 4
      | _ => 2)
    | _ => none
  -- under-applied introduction rules (used as functions): eta-expand
  let fullArity : Option Nat := match c with
    | ``Or.inl | ``Or.inr => some 3 | ``And.intro | ``Iff.intro | ``Exists.intro => some 4
    | ``id => some 2 | ``Nat.rec => some 4
    | _ => none
  if let some n := fullArity then
    if args.size < n then return ← lPf (← etaExpand e)
  match arity with
  | some n =>
    if args.size > n then
      let e' := mkAppN e.getAppFn (args.extract 0 n)
      let p ← try lConst' c (args.extract 0 n) e' catch ex => throwError "{c}: {ex.toMessageData}"
      return ← applyArgs p (args.extract n args.size).toList
  | none => pure ()
  try lConst' c args e catch ex => throwError "{c}: {ex.toMessageData}"

partial def lConst' (c : Name) (args : Array Expr) (e : Expr) : PM Pf := do
  let a (i : Nat) := args[i]!
  match c, args.size with
  | ``Classical.not_imp, 2 =>
    return ⟨← lP (← inferType e),"(a1i (noteqi (imeq2i notnot)))"⟩
  | ``funext, 5 =>
    coerce (← lPf (a 4)) (← lP (← inferType e))
  | ``Classical.not_forall, 2 =>
    unless (← isV (a 0)) || (← isNat (a 0)) do
      throwError "Classical.not_forall: unsupported quantified domain {a 0}"
    let target ← lP (← inferType e)
    let .app "iff" [L,_] := target | throwError "Classical.not_forall: {target}"
    let .app "not" [.app "al" [.var x,P]] := L | throwError "Classical.not_forall: {L}"
    let mut R := wex x (wn P)
    let mut pf := s!"(a1i (bicom (!! exnal {x})))"
    if ← isNat (a 0) then
      let .app "im" [guard,B] := P | throwError "Classical.not_forall: natural guard missing"
      unless guard == naturalGuard (cv x) do throwError "Classical.not_forall: unexpected guard"
      R := wex x (wa guard (wn B))
      pf := s!"(bitrd {pf} (a1i (!! exeqi {x} (noteqi (imeq2i notnot)))))"
    coerce ⟨wb L R,pf⟩ target
  | ``false_iff, 1 =>
    let target ← lP (← inferType e)
    let .app "iff" [P,Q] := target | throwError "false_iff: {target}"
    return ⟨target,← eqv [] P Q⟩
  | ``iff_self, 1 =>
    let P ← lP (a 0)
    return ⟨wb (wb P P) wtru,s!"(a1i (ibii (a1i itru) (a1i (! biid $ {P} $))))"⟩
  | ``True.intro, 0 => return ⟨wtru,"(a1i itru)"⟩
  | ``implies_true, 1 =>
    let target ← lP (← inferType e)
    let .app "iff" [P,T] := target | throwError "implies_true: {target}"
    unless T == wtru do throwError "implies_true: expected truth"
    return ⟨target,s!"(a1i (ibii (a1i itru) (a1i {← closedTruthProof P})))"⟩
  | ``implies_congr_ctx, 6 | ``imp_congr_ctx, 6 =>
    let ci := if c == ``implies_congr_ctx then 1 else 2
    let bi := if c == ``implies_congr_ctx then 2 else 1
    let h₁ ← coerce (← lPf (a 4)) (wb (← lP (a 0)) (← lP (a ci)))
    let h₂ ← coerce (← lPf (a 5)) (wi (← lP (a ci)) (wb (← lP (a bi)) (← lP (a 3))))
    return ⟨← lP (← inferType e),s!"(bitrd (imeq1d {h₁.pf}) (syl imeq2a {h₂.pf}))"⟩
  | ``forall_congr, 4 =>
    if ← isBool (a 0) then
      throwError "unsupported Bool quantification: source deep inductive semantics is required"
    let target ← lP (← inferType e)
    withLocalDeclD `congrIndex (a 0) fun x => do
      let n ← freshP "x"
      let isNatural ← isNat (a 0)
      if (← isV (a 0)) || isNatural then
        let guard := naturalGuard (cv n)
        let h ← withReader (fun ctx => { ctx with
          sets := (x.fvarId!,n) :: ctx.sets,
          hyps := if isNatural then ctx.hyps.push (x.fvarId!,guard) else ctx.hyps }) do
            lPf (mkApp (a 3) x)
        let .app "iff" [P,Q] := h.stmt | throwError "forall_congr: {h.stmt}"
        let (P,Q,pf) := if isNatural then (wi guard P,wi guard Q,s!"(imeq2da {h.pf})")
          else (P,Q,h.pf)
        coerce ⟨wb (wal n P) (wal n Q),s!"(!! aleqd {n} {pf})"⟩ target
      else if ← Meta.isProp (a 0) then
        let guard ← lP (a 0)
        let h ← withReader (fun ctx => { ctx with hyps := ctx.hyps.push (x.fvarId!,guard) }) do
          lPf (mkApp (a 3) x)
        let .app "iff" [P,Q] := h.stmt | throwError "forall_congr: {h.stmt}"
        coerce ⟨wb (wi guard P) (wi guard Q),s!"(imeq2da {h.pf})"⟩ target
      else throwError "forall_congr: unsupported domain {a 0}"
  | ``Nat.one_ne_zero, 0 =>
    return ⟨← lP (← inferType e),
      "(a1i (ax_mp nzc_pos_not_zero (mpbir (nsc_mem nzc_set) (orr (! eqsid $ nzc $)))))"⟩
  | ``Nat.succ_ne_self, 1 =>
    unless ← natPreludeAvailable.get do throwError "successor irreflexivity requires the proved Nat bootstrap"
    let C ← lC (a 0)
    let x ← freshP "x"; let y ← freshP "y"
    let mem := wcel (cv x) (cv y)
    let rev := wcel (cv y) (cv x)
    -- no_two_cycle is a proved bootstrap dependency, not a trusted law.
    let body := wal y (wi mem (wi rev wfal))
    let all : Pf := ⟨wal x body,s!"(a1i (!! cl_no_two_cycle {x} {y}))"⟩
    let one ← inst' all x body (a 0)
    let .app "al" [.var v,P] := one.stmt | throwError "successor irreflexivity: {one.stmt}"
    let twice ← inst' one v P (a 0)
    let noSelf := s!"(sylib imfal (exp (mpd anr (mpd anr (anwl {twice.pf})))))"
    let memSucc := s!"(mpbir (nsc_mem {← issetPf C}) (orr (! eqsid $ {C} $)))"
    let memSelf := s!"(mpbid (wceleq2d anr) (a1i {memSucc}))"
    return ⟨← lP (← inferType e),
      s!"(sylib imfal (exp (sylc absurd (anwl {noSelf}) {memSelf})))"⟩
  | ``Classical.byContradiction, 2 =>
    let P ← lP (a 0)
    let h ← coerce (← lPf (a 1)) (wn (wn P))
    return ⟨P,s!"(syl dne {h.pf})"⟩
  | ``Or.resolve_left, 4 | ``Or.resolve_right, 4 =>
    let h ← exposePf (← lPf (a 2))
    let .app "or" [A,B] := h.stmt | throwError "{c}: {h.stmt}"
    let left := c == ``Or.resolve_left
    let neg ← coerce (← lPf (a 3)) (wn (if left then A else B))
    let absurd := s!"(exp (syl efal (sylc absurd (anwl {neg.pf}) anr)))"
    return ⟨if left then B else A,
      s!"(mpd {h.pf} (eord {if left then absurd else "idd"} {if left then "idd" else absurd}))"⟩
  | ``Nat.rec, 4 => natRecProof (a 0) (a 1) (a 2) (a 3) e
  | ``Nat.eq_zero_or_pos, 1 =>
    let n ← freshP "n"
    let m ← freshP "i"
    let zero : M := .app "nzc" []
    let P := wo (wceq (cv n) zero) (wcel zero (cv n))
    let base : Pf := ⟨P.subst n zero,"(syl orl eqsidd)"⟩
    let stepBody := wi (naturalGuard (cv m)) (wi (P.subst n (cv m)) (P.subst n (.app "nsc" [cv m])))
    let step : Pf := ⟨wal m stepBody,s!"(a1i (!! ax_gen {m} (a1i nzc_or_pos_succ)))"⟩
    natInductionProof n P base step (a 0) (← lP (← inferType e))
  | ``Nat.pos_iff_ne_zero, 1 =>
    let cases ← lConst' ``Nat.eq_zero_or_pos #[a 0] (mkApp (mkConst ``Nat.eq_zero_or_pos) (a 0))
    return ⟨← lP (← inferType e),s!"(sylc bi3 (a1i nzc_pos_not_zero) {cases.pf})"⟩
  | ``Nat.not_lt_zero, 1 =>
    return ⟨← lP (← inferType e),"(a1i nzc_no_members)"⟩
  | ``Nat.lt_succ_iff_lt_or_eq, 2 =>
    let A ← lC (a 0)
    return ⟨← lP (← inferType e),s!"(a1i (nsc_mem {← issetPf A}))"⟩
  | ``Exists.intro, 4 =>
    let P ← lP (← inferType e)
    let .app "ex" [.var x, Q] := P | throwError "Exists.intro: {P}"
    let ph ← lPf (a 3)
    let C ← lC (a 2)
    let ph ← if (a 0).isProp then do
        let .app "an" [guard,R] := Q | throwError "proposition existential has no universe conjunct"
        unless guard == (← propGuard (cv x)) do throwError "unexpected proposition existential guard"
        let hp ← coerce ph (R.subst x C)
        pure (gAnd (← propGuardPf (a 2)) hp)
      else if ← isNat (a 0) then do
        let .app "an" [guard,R] := Q | throwError "natural existential has no membership conjunct"
        unless guard == naturalGuard (cv x) do throwError "unexpected natural existential guard"
        let hp ← coerce ph (R.subst x C)
        pure (gAnd (← natPf C) hp)
      else pure ph
    let ph ← coerce ph (Q.subst x C)
    match C with
    | .app "cv" [.var _] =>
      let ex ← eqv [(x, C, "cveq")] Q (Q.subst x C)
      return { stmt := P, pf := s!"(syl (!! iexe {x} {ex}) {ph.pf})" }
    | _ =>
      let w ← freshP "w"
      let ew ← eqv [(x, cv w, "cveq")] Q (Q.subst x (cv w))
      let e2 ← eqv [(w, C, "id")] (Q.subst x (cv w)) (Q.subst x C)
      let step := s!"(syl (!! iexe {x} {ew}) (mpbird (anwr {e2}) (anwl {ph.pf})))"
      return { stmt := P, pf := s!"(mpi {← issetPf C w} (!! eexda {w} {step}))" }
  | ``Exists.casesOn, 5 => existsElim (← lPf (a 3)) (a 4)
  | ``Exists.elim, 5 => existsElim (← lPf (a 3)) (a 4)
  | ``And.intro, 4 =>
    let p ← lPf (a 2); let q ← lPf (a 3)
    return { stmt := wa p.stmt q.stmt, pf := s!"(iand {p.pf} {q.pf})" }
  | ``And.left, 3 =>
    let p ← exposePf (← lPf (a 2))
    if let .app "wtgu" [.var u] := p.stmt then return ← wtguProj true p u
    let .app "an" [x, _] := p.stmt | throwError "And.left of {p.stmt}"
    return { stmt := x, pf := s!"(syl anl {p.pf})" }
  | ``And.right, 3 =>
    let p ← exposePf (← lPf (a 2))
    if let .app "wtgu" [.var u] := p.stmt then return ← wtguProj false p u
    let .app "an" [_, y] := p.stmt | throwError "And.right of {p.stmt}"
    return { stmt := y, pf := s!"(syl anr {p.pf})" }
  | ``And.casesOn, 5 =>
    let p ← exposePf (← lPf (a 3))
    let .app "an" [x, y] := p.stmt | throwError "And.casesOn of {p.stmt}"
    withHyps (a 4) [x, y] fun r =>
      return { stmt := r.stmt, pf := s!"(mpd {p.pf} (impd (exp (exp {r.pf}))))" }
  | ``Or.inl, 3 =>
    let p ← lPf (a 2); let B ← lP (a 1)
    return { stmt := wo p.stmt B, pf := s!"(syl orl {p.pf})" }
  | ``Or.inr, 3 =>
    let p ← lPf (a 2); let A ← lP (a 0)
    return { stmt := wo A p.stmt, pf := s!"(syl orr {p.pf})" }
  | ``Or.casesOn, 6 =>
    let p ← exposePf (← lPf (a 3))
    let .app "or" [x, y] := p.stmt | throwError "Or.casesOn of {p.stmt}"
    let r1 ← withHyps (a 4) [x] pure
    let r2 ← withHyps (a 5) [y] pure
    let r2 ← coerce r2 r1.stmt
    return { stmt := r1.stmt, pf := s!"(mpd {p.pf} (eord (exp {r1.pf}) (exp {r2.pf})))" }
  | ``Or.elim, 6 =>
    let p ← exposePf (← lPf (a 3))
    let C ← lP (a 2)
    let f ← lPf (a 4); let g ← lPf (a 5)
    let f ← coerce f (wi (← lP (a 0)) C); let g ← coerce g (wi (← lP (a 1)) C)
    return { stmt := C, pf := s!"(mpd {p.pf} (eord {f.pf} {g.pf}))" }
  | ``Iff.intro, 4 =>
    let p ← lPf (a 2); let q ← lPf (a 3)
    let .app "im" [x, y] := p.stmt | throwError "Iff.intro"
    let q ← coerce q (wi y x)
    return { stmt := wb x y, pf := s!"(sylc bi3 {p.pf} {q.pf})" }
  | ``Iff.mp, 4 =>
    let p ← lPf (a 2)
    let .app "iff" [x, y] := p.stmt | throwError "Iff.mp of {p.stmt}"
    let q ← coerce (← lPf (a 3)) x
    return { stmt := y, pf := s!"(mpbid {p.pf} {q.pf})" }
  | ``Iff.mpr, 4 =>
    let p ← lPf (a 2)
    let .app "iff" [x, y] := p.stmt | throwError "Iff.mpr of {p.stmt}"
    let q ← coerce (← lPf (a 3)) y
    return { stmt := x, pf := s!"(mpbird {p.pf} {q.pf})" }
  | ``False.elim, 2 =>
    let p ← lPf (a 1); let C ← lP (a 0)
    return { stmt := C, pf := s!"(syl efal {(← coerce p wfal).pf})" }
  | ``absurd, 4 =>
    let p ← lPf (a 2); let q ← lPf (a 3); let C ← lP (a 1)
    let q ← coerce q (wn p.stmt)
    return { stmt := C, pf := s!"(sylc absurd {q.pf} {p.pf})" }
  | ``id, 2 => lPf (a 1)
  | ``rfl, 2 | ``Eq.refl, 2 =>
    if (← isV (a 0)) || (← isNat (a 0)) then let C ← lC (a 1); return { stmt := wceq C C, pf := "eqsidd" }
    unless (a 0).isProp do throwError "unsupported equality data type {a 0}: source deep inductive semantics is required"
    let P ← lP (a 1); return { stmt := wb P P, pf := "biidd" }
  | ``Ne.symm, 4 =>
    let p ← lPf (a 3)
    let .app "not" [.app "eqs" [x, y]] := p.stmt | throwError "Ne.symm of {p.stmt}"
    return { stmt := wn (wceq y x), pf := s!"(mpbid (a1i (noteqi eqscomb)) {p.pf})" }
  | ``Eq.symm, 4 =>
    let p ← lPf (a 3)
    match p.stmt with
    | .app "eqs" [x, y] => return { stmt := wceq y x, pf := s!"(eqscomd {p.pf})" }
    | .app "iff" [x, y] => return { stmt := wb y x, pf := s!"(bicomd {p.pf})" }
    | s => throwError "Eq.symm of {s}"
  | ``propext, 3 => lPf (a 2)
  | ``Iff.rfl, 1 => let P ← lP (a 0); return { stmt := wb P P, pf := "biidd" }
  -- conditionals: case split on the condition (`dite` in a proof, from `split`)
  | ``dite, 5 | ``ite, 5 =>
    unless ← Meta.isProp (a 0) do throwError "{c} at a non-propositional type in a proof"
    let P ← lP (a 0)
    let t ← lPf (a 3); let f ← lPf (a 4)
    let C ← lP (a 1)
    let t ← coerce t (wi C P); let f ← coerce f (wi (wn C) P)
    return { stmt := P, pf := s!"(mpi em (eord {t.pf} {f.pf}))" }
  -- the equation lemmas of `if` on `V`
  | ``ite_eq_left, 6 | ``if_pos, 6 | ``dite_eq_left, 6 | ``dif_pos, 6
  | ``ite_eq_right, 6 | ``if_neg, 6 | ``dite_eq_right, 6 | ``dif_neg, 6 =>
    let pos := c == ``ite_eq_left || c == ``if_pos || c == ``dite_eq_left || c == ``dif_pos
    let hc ← lPf (a 2)
    let S ← lP (← inferType e)
    let .app "eqs" [L, R] := S | throwError "{c}: {S}"
    let .app "ifc" [C, A, B] := L | throwError "{c}: {L}"
    let hc ← coerce hc (if pos then C else wn C)
    let branch := if pos then A else B
    let p : Pf := { stmt := wceq L branch, pf := s!"(syl {if pos then "ifpos" else "ifneg"} {hc.pf})" }
    let _ := R
    coerce p S
  | ``ite_eq_left_of_eq_true, 6 =>
    let h ← lPf (a 5)
    let S ← lP (← inferType e)
    let .app "eqs" [L,_] := S | throwError "{c}: {S}"
    let .app "ifc" [_,A,_] := L | throwError "{c}: {L}"
    coerce ⟨wceq L A,s!"(syl ifpos (mpbird {h.pf} (a1i itru)))"⟩ S
  | ``ite_eq_right_of_eq_false, 6 =>
    let h ← lPf (a 5)
    let S ← lP (← inferType e)
    let .app "eqs" [L,_] := S | throwError "{c}: {S}"
    let .app "ifc" [_,_,B] := L | throwError "{c}: {L}"
    coerce ⟨wceq L B,s!"(syl ifneg (sylib imfal (bi1d {h.pf})))"⟩ S
  | ``eq_true, 2 =>
    let h ← lPf (a 1)
    return { stmt := wb h.stmt wtru, pf := s!"(sylc bi3 (a1i (a1i itru)) (syl ax_1 {h.pf}))" }
  | ``eq_false, 2 =>
    let P ← lP (a 0)
    let h ← coerce (← lPf (a 1)) (wn P)
    return { stmt := wb P wfal, pf := s!"(sylc bi3 (sylibr imfal {h.pf}) (a1i efal))" }
  | ``of_eq_true, 2 =>
    let h ← lPf (a 1)
    let .app "iff" [P, _] := h.stmt | throwError "of_eq_true of {h.stmt}"
    return { stmt := P, pf := s!"(mpbird {h.pf} (a1i itru))" }
  | ``eq_self, 2 =>
    if (← isV (a 0)) || (← isNat (a 0)) then
      let A ← lC (a 1)
      return { stmt := wb (wceq A A) wtru, pf := s!"(a1i (ibii (a1i itru) (a1i (! eqsid $ {A} $))))" }
    unless (a 0).isProp do throwError "unsupported equality data type {a 0}: source deep inductive semantics is required"
    let P ← lP (a 1)
    return { stmt := wb (wb P P) wtru, pf := s!"(a1i (ibii (a1i itru) (a1i (! biid $ {P} $))))" }
  | ``congrFun', 6 | ``congrFun, 6 =>
    -- `congrFun' (congrArg f h) b` is `congrArg (fun x => f x b) h` (`f x` may
    -- be a function of propositions, which do not quantify)
    if (a 4).isAppOfArity ``congrArg 6 then
      let ca := (a 4).getAppArgs
      let f' := Expr.lam `x ca[0]! (mkApp (mkApp (ca[4]!.liftLooseBVars 0 1) (.bvar 0))
        ((a 5).liftLooseBVars 0 1)) .default
      return ← lConst' ``congrArg #[ca[0]!, ca[1]!, ca[2]!, ca[3]!, f', ca[5]!] e
    -- `h : f = g` is pointwise (`A. x f x == g x`); instantiate it at `a`
    let h ← lPf (a 4)
    applyArgs h [a 5]
  | ``Classical.em, 1 =>
    let P ← lP (a 0)
    return { stmt := wo P (wn P), pf := "(a1i em)" }
  | ``congr, 8 =>
    -- `congr (congrArg f h₁) h₂ : f a₁ b₁ = f a₂ b₂`: rewrite one argument,
    -- then the other
    if (a 6).isAppOfArity ``congrArg 6 then
      let ca := (a 6).getAppArgs
      let f := ca[4]!
      let lam1 := Expr.lam `x ca[0]! (mkApp (mkApp (f.liftLooseBVars 0 1) (.bvar 0))
        ((a 4).liftLooseBVars 0 1)) .default
      let lam2 := Expr.lam `y (a 0) (mkApp ((mkApp f ca[3]!).liftLooseBVars 0 1) (.bvar 0)) .default
      let p1 ← lConst' ``congrArg #[ca[0]!, (a 1), ca[2]!, ca[3]!, lam1, ca[5]!] e
      let p2 ← lConst' ``congrArg #[(a 0), (a 1), (a 4), (a 5), lam2, (a 7)] e
      return match p1.stmt, p2.stmt with
        | .app "eqs" [l, _], .app "eqs" [_, r] => { stmt := wceq l r, pf := s!"(eqstrd {p1.pf} {p2.pf})" }
        | .app "iff" [l, _], .app "iff" [_, r] => { stmt := wb l r, pf := s!"(bitrd {p1.pf} {p2.pf})" }
        | _, _ => p1
    -- `f₁ a₁ = f₂ a₂` from `f₁ = f₂` (pointwise) and `a₁ = a₂`
    let h1 ← applyArgs (← lPf (a 6)) [a 4]
    let h2 ← lPf (a 7)
    let .app "eqs" [S, T] := h2.stmt | throwError "congr of {h2.stmt}"
    let G1 ← lC (mkApp (a 3) (a 4))
    let G2 ← lC (mkApp (a 3) (a 5))
    let G1' := match h1.stmt with | .app "eqs" [_, r] => r | _ => G1
    let e ← eqvCong S T h2.pf G1' G2
    let .app "eqs" [L, _] := h1.stmt | throwError "congr: {h1.stmt}"
    return { stmt := wceq L G2, pf := s!"(eqstrd {h1.pf} {e})" }
  | ``id, 1 =>
    let P ← lP (a 0)
    return { stmt := wi P P, pf := "(a1i id)" }
  | ``Eq.trans, 6 =>
    let p ← lPf (a 4); let q ← lPf (a 5)
    match p.stmt, q.stmt with
    | .app "eqs" [x,y], .app "eqs" [y',z] =>
      let q ← if y == y' then pure q.pf else do pure s!"(eqstrd {← eqv [] y y'} {q.pf})"
      return { stmt := wceq x z, pf := s!"(eqstrd {p.pf} {q})" }
    | .app "iff" [x,y], .app "iff" [y',z] =>
      let q ← if y == y' then pure q.pf else do pure s!"(bitrd {← eqv [] y y'} {q.pf})"
      return { stmt := wb x z, pf := s!"(bitrd {p.pf} {q})" }
    | s, _ => throwError "Eq.trans of {s}"
  | ``Classical.choose_spec, 3 =>
    -- `choose_spec (h : ∃ x, p x) : p (choose h)`, by `gchab` at a set `y`
    -- equal to `gch {x | p}`
    let hp ← lPf (a 2)
    let .app "ex" [.var x, P] := hp.stmt | throwError "choose_spec of {hp.stmt}"
    -- a copy of `P` with its own bound variables, to substitute into `P`
    let P' ← (M.freshen (fun b => modifyGet fun n => (s!"{b.takeWhile Char.isAlpha}{n}", n + 1)) P : StateRefT Nat MetaM M)
    let E : M := .app "gch" [.app "ab" [.var x, P']]
    let y ← freshP "w"
    -- and the statement gets a third copy, so no binder of the rewrite occurs
    -- in the context
    let P1 ← (M.freshen (fun b => modifyGet fun n => (s!"{b.takeWhile Char.isAlpha}{n}", n + 1)) P : StateRefT Nat MetaM M)
    let Py := P1.subst x (cv y)
    let sb ← eqv [(x, cv y, "cveq")] P Py
    -- the context says `cv y == gch {x | P}`; `E` is its renamed copy
    let E0 : M := .app "gch" [.app "ab" [.var x, P]]
    let toE := s!"(eqstrd anr (a1i (trud {← eqv [] E0 E})))"
    let rw ← eqv [(y, E, toE)] Py (P1.subst x E)
    let step := s!"(mpbid {rw} (sylib (!! sbe {x} {sb}) (sylc (!! gchab {x}) (anwl {hp.pf}) anr)))"
    let r : Pf := { stmt := P1.subst x E, pf := s!"(mpi (!! ax_gch1 {y}) (!! eexda {y} {step}))" }
    -- The proof uses fresh copies of the choice predicate. Convert back to
    -- the actual Lean conclusion before this result is used for rewriting.
    coerce r (← lP (← inferType e))
  | ``Eq.mpr, 4 | ``Eq.mp, 4 =>
    let h ← lPf (a 2)
    let .app "iff" [x, y] := h.stmt | throwError "{c} of {h.stmt}"
    if c == ``Eq.mpr then
      let b ← coerce (← lPf (a 3)) y
      return { stmt := x, pf := s!"(mpbird {h.pf} {b.pf})" }
    else
      let b ← coerce (← lPf (a 3)) x
      return { stmt := y, pf := s!"(mpbid {h.pf} {b.pf})" }
  | ``congrArg, 6 =>
    -- `congrArg (f : α → β) (h : s = t) : f s = f t`, for `α` either `V` or
    -- `Prop`: rewrite inside `f`'s body
    if (← isBool (a 0)) || (← isBool (a 1)) then
      throwError "unsupported Bool congrArg: source deep inductive semantics is required"
    let h ← lPf (a 5)
    if let .app "al" [.var x,.app "iff" [P,Q]] := h.stmt then
      if (a 4).isAppOfArity ``Exists 1 then
        return ← coerce ⟨wb (wex x P) (wex x Q),s!"(syl (!! exeq {x}) {h.pf})"⟩
          (← lP (← inferType e))
    let (S, T) ← match h.stmt with
      | .app "eqs" [S, T] | .app "iff" [S, T] => pure (S, T)
      | s => throwError "congrArg of {s}"
    lambdaTelescope (← etaExpand (a 4)) fun xs body => do
      let #[x] := xs | throwError "congrArg of a non-unary function {a 4} : {← inferType (a 4)}"
      let nm ← freshP "w"
      let isSet := (← isV (a 0)) || (← isNat (a 0))
      unless isSet || (a 0).isProp do
        throwError "unsupported congrArg data domain {a 0}: source deep inductive semantics is required"
      withReader (fun c => if isSet then { c with sets := (x.fvarId!, nm) :: c.sets }
          else { c with props := (x.fvarId!, nm) :: c.props }) do
        let B ← if (← inferType body).isProp then lP body else lC body
        let sub := fun r => if isSet then B.subst nm r else B.substVar nm r
        let e ← eqvCong S T h.pf (sub S) (sub T)
        let stmt := if isClass B then wceq (sub S) (sub T) else wb (sub S) (sub T)
        return { stmt, pf := e }
  | ``Eq.ndrec, 6 | ``Eq.rec, 6 =>
    -- `@Eq.ndrec V s motive m t h : motive t`
    let m ← lPf (a 3)
    let h ← lPf (a 5)
    lambdaTelescope (a 2) fun xs body => do
      let x := xs[0]!
      let nm ← freshP "w"
      let ty ← inferType x
      if ty.isProp then
        let .app "iff" [S,T] := h.stmt | throwError "propositional {c} of {h.stmt}"
        let (S',es) ← logicalNormalize S
        let (T',et) ← logicalNormalize T
        let h' := s!"(bitrd (bitrd (a1i (bicom {es})) {h.pf}) (a1i {et}))"
        return ← withReader (fun c => { c with props := (x.fvarId!,nm) :: c.props }) do
          let B ← lP body
          let source := B.substVar nm S'
          let target := B.substVar nm T'
          let m ← coerce m source
          let conversion ← eqvCong S' T' h' source target
          coerce ⟨target,s!"(mpbid {conversion} {m.pf})"⟩ (← lP (← inferType e))
      unless (← isV ty) || (← isNat ty) do
        throwError "unsupported equality transport data type {ty}: source deep inductive semantics is required"
      let .app "eqs" [S, T] := h.stmt | throwError "{c} of {h.stmt}"
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        let B ← lP body
        let m ← coerce m (B.subst nm S)
        -- `H := cv nm == S`-free route: rewrite `B[S]` to `B[T]` under `G`
        let e ← eqvRewrite S T h.pf B nm
        return { stmt := B.subst nm T, pf := s!"(mpbid {e} {m.pf})" }
  | _, _ =>
    if c == `ConLeche.SetTheory.mem_image && args.size ≥ 3 then
      -- the bridge's schema, at the lowered body of `f`
      lambdaTelescope (← etaExpand (a 2)) fun xs body => do
        let #[x] := xs | throwError "mem_image of a non-unary function"
        let y ← freshP "y"
        withReader (fun c => { c with sets := (x.fvarId!, y) :: c.sets }) do
          let F ← lC body
          let av ← freshP "a"; let zv ← freshP "z"
          let S := wal av (wal zv (wb (wcel (cv zv) (.app "imgc" [.var y, F, cv av]))
            (wex y (wa (wcel (cv y) (cv av)) (wceq (cv zv) F)))))
          let p : Pf := { stmt := S, pf := s!"(a1i (! cl_mem_image {y} {av} {zv} $ {F} $))" }
          applyArgs p (args.extract 3 args.size).toList
    else if (`ConLeche).isPrefixOf c && !handPorted.contains c &&
        (← isGeneric (← getConstInfo c).type) then
      -- generic in a function, predicate or proposition: cite the schematic
      -- theorem, with the schematic variables instantiated
      let base := mkAppN e.getAppFn (args.extract 0 2)
      let (S, bs) ← schemaStmt (← inferType base)
      let rest := (args.extract 2 args.size).toList
      unless rest.length ≥ bs.size do throwError "{c}: under-applied generic theorem"
      let S0 := S
      let mut S := S
      let mut mathArgs : Array String := #[]
      let mut hypArgs : Array String := #[]
      let mut others : Array Expr := #[]
      let mut schemaVars : List String := []
      for (b, arg) in bs.toList.zip rest do
        match b with
        | .schema p isCls dep =>
          let m ← match dep with
            | none => lP arg
            | some y => lambdaTelescope (← etaExpand arg) fun ys body => do
              let #[yv] := ys | throwError "{c}: schematic argument of arity {ys.size}"
              withReader (fun c => { c with sets := (yv.fvarId!, y) :: c.sets }) do
                if (← inferType body).isProp then lP body else lC body
          S := S.substVar p m
          schemaVars := schemaVars ++ m.vars
          mathArgs := mathArgs.push s!"$ {m} $"
          if let (true, some y) := (isCls, dep) then hypArgs := hypArgs.push s!"(!! ax_gen {y} {← issetPf m})"
        | _ => others := others.push arg
      let bnd := (binders S0).eraseDups
      let pf := s!"(a1i (!! {mm0Name c} {" ".intercalate (bnd ++ hypArgs.toList)}))"
      -- A schematic function may depend on caller sets such as C or I.
      -- Keep citation binders fresh instead of capturing those dependencies.
      let p ← alignCite { stmt := S, pf } others.toList schemaVars
      applyArgs p (others.toList ++ rest.drop bs.size)
    else if c.getPrefix == `ConLeche.SetTheory || (`ConLeche).isPrefixOf c then
      -- a con-leche theorem: instantiate `V` and the instance
      let V := (← read).V
      let _ := V
      let base := mkAppN (.const c (← mkFreshLevelMVars (← getConstInfo c).numLevelParams)) (args.extract 0 2)
      let ty ← inferType base
      let S ← withReader (fun c => { c with cache := c.cache }) (do
        let cache ← IO.mkRef {}
        withReader (fun c => { c with cache }) (lP ty))
      let bs := (binders S).eraseDups
      let p : Pf := { stmt := S, pf := s!"(a1i (!! {mm0Name c} {" ".intercalate bs}))" }
      applyArgs (← alignCite p (args.extract 2 args.size).toList) (args.extract 2 args.size).toList
    else match ← deltaExpand? e with
      -- a definition (a `match` auxiliary, …): expand it
      | some e' => lPf e'
      | none =>
        -- Elaborator-generated proof auxiliaries are traversed through their
        -- checked source bodies; they are not independent theorem citations.
        if c.isInternal || c.toString.startsWith "_private." ||
            (c.isStr && c.getString!.startsWith "_simp_") then
          if let .thmInfo t ← getConstInfo c then
            let value := t.value.instantiateLevelParams t.levelParams e.getAppFn.constLevels!
            return ← lPf (mkAppN value args).headBeta
        throwError "unsupported constant {c} with {args.size} arguments"

/-- A proof of `G -> (B[S] <-> B[T])` from `hp : G -> S == T`, where `B`
mentions the variable `x` (as `cv x`). -/
partial def eqvRewrite (S T : M) (hp : String) (B : M) (x : String) : PM String := do
  -- eqv with the substitution read as `cv x == T` after instantiating `x := S`
  -- is the same as proving `B[S] <-> B[T]` by congruence from `S == T`
  eqvCong S T hp (B.subst x S) (B.subst x T)

/-- Congruence from class equality `G -> S == T` or propositional equivalence
`G -> (S <-> T)`, replacing occurrences of `S` by `T` in `P`. -/
partial def eqvCong (S T : M) (hp : String) (P Q : M) : PM String := withIncRecDepth do
  if P == Q then return ← eqv [] P Q
  if P == S && Q == T then return hp
  if T == wtru || T == wfal then
    let positive := T == wtru
    let guard := if positive then s!"(mpbird {hp} (a1i itru))"
      else s!"(sylib imfal (bi1d {hp}))"
    return ← eqvProp S positive guard P Q
  if S == wtru || S == wfal then
    let positive := S == wtru
    let h := s!"(bicomd {hp})"
    let guard := if positive then s!"(mpbird {h} (a1i itru))"
      else s!"(sylib imfal (bi1d {h}))"
    let e ← eqvProp T positive guard Q P
    return if isClass P then s!"(eqscomd {e})" else s!"(bicomd {e})"
  if let some (P',pr) ← sbStep P then
    return s!"(bitrd (a1i {pr}) {← eqvCong S T hp P' Q})"
  if let some (Q',pr) ← sbStep Q then
    return s!"(bitr4d {← eqvCong S T hp P Q'} (a1i {pr}))"
  if let .app "sbc" [.var y,A,B] := P then
    if let .app "cv" [.var x] := T then
      if A == S && B.subst y T == Q then
        return s!"(bicomd {← eqv [(x,S,s!"(eqscomd {hp})")] Q P})"
  if let .app "sbc" [.var y,A,B] := Q then
    if let .app "cv" [.var x] := S then
      if A == T && B.subst y S == P then
        return ← eqv [(x,T,hp)] P Q
  match P, Q with
  | .app "sbs" [.var t, .var y, B], .app "sbs" [.var t', .var y', B'] =>
    if y == y' && B == B' && S == cv t && T == cv t' then
      return s!"(syl (!! sbseq1c {y}) (syl cvinj {hp}))"
    if t == t' && y == y' then return s!"(!! sbseq2d {y} {← eqvCong S T hp B B'})"
    throwError "eqvCong: {P} vs {Q}"
  | .app "sb" [.var t, .var y, B], .app "sb" [.var t', .var y', B'] =>
    if y == y' && B == B' && S == cv t && T == cv t' then
      return s!"(syl (!! sbeq1 {y}) (syl cvinj {hp}))"
    throwError "eqvCong: {P} vs {Q}"
  | .app "sbc" [.var y, A, p0], .app "sbc" [.var y', B, p1] =>
    if y != y' || p0 != p1 then throwError "eqvCong: {P} vs {Q}"
    return s!"(!! sbceqd {y} {← eqvCong S T hp A B})"
  | .app "sb" [.var t, .var y, p0], .app "sbc" [.var y', B, p1] =>
    if y != y' || p0 != p1 then throwError "eqvCong: {P} vs {Q}"
    return s!"(bitrd (a1i (bicom (!! sbccv {y}))) (!! sbceqd {y} {← eqvCong S T hp (cv t) B}))"
  | .app "sbc" [.var y, A, p0], .app "sb" [.var t, .var y', p1] =>
    if y != y' || p0 != p1 then throwError "eqvCong: {P} vs {Q}"
    return s!"(bitrd (!! sbceqd {y} {← eqvCong S T hp A (cv t)}) (a1i (!! sbccv {y})))"
  | .app "al" [.var x, P1], .app "al" [.var y, Q1] =>
    if x == y then return s!"(!! aleqd {x} {← eqvCong S T hp P1 Q1})"
    throwError "eqvCong: renaming under a binder"
  | .app "imgc" [.var x, F1, A1], .app "imgc" [.var y, F2, A2] =>
    if x == y then return s!"(!! imgceqd {x} {← eqvCong S T hp F1 F2} {← eqvCong S T hp A1 A2})"
    throwError "eqvCong: renaming under imgc"
  | .app "ab" [.var x, P1], .app "ab" [.var y, Q1] =>
    if x == y then return s!"(!! abeqd {x} {← eqvCong S T hp P1 Q1})"
    throwError "eqvCong: renaming under a binder"
  | .app "ex" [.var x, P1], .app "ex" [.var y, Q1] =>
    if x == y then return s!"(!! exeqd {x} {← eqvCong S T hp P1 Q1})"
    throwError "eqvCong: renaming under a binder"
  | .app f as, .app g bs =>
    if f != g || as.length != bs.length then throwError "eqvCong: {P} vs {Q}"
    match ← eqdForM f with
    | some l =>
      let d? := (← defRegistry.get).byName[f]?
      let mut pairs : List (M × M) := []
      let mut i := 0
      for p in as.zip bs do
        let drop := match d? with
          | some d => d.params[i]?.map (·.2) == some "bnd"
          | none => match p.1 with
            | .var v => (f.startsWith "dc_" || f.startsWith "dw_") && isBoundArg v
            | _ => false
        if !drop then pairs := pairs ++ [p]
        i := i + 1
      let native := ["wel","eq","wkp","wsng","wupr","sss","weqnt","wtgu"].contains f
      let ps ← pairs.mapM fun p =>
        if native && p.1 == p.2 then pure "eqidd" else eqvCong S T hp p.1 p.2
      return s!"({← boundNames f as l} {" ".intercalate ps})"
    | none => throwError "eqvCong: no congruence lemma for {f}"
  | _, _ => throwError "eqvCong: {P} vs {Q}"
end

/-- The lowered statement, as the compiler would declare it. -/
def lowerSchema (c : Name) : MetaM String := do
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs body => do
    unless xs.size ≥ 2 do throwError "{c}: not of the form ∀ V [SetTheory V], P"
    let ty ← mkForallFVars (xs.extract 2 xs.size) body
    let go : PM String := do
      let (S, bs) ← schemaStmt ty
      return s!"theorem {mm0Name c}{declBinders S bs}:\n  $ {S} $"
    (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[], auxBase := mm0Name c }).run' 0

/-- Lower a con-leche theorem to an MM1 theorem. -/
def lowerTheorem (c : Name) : MetaM String := do
  let ci ← getConstInfo c
  let some v := (match ci with | .thmInfo t => some t.value | _ => ci.value? (allowOpaque := true)) | throwError "{c} has no proof"
  let ty := ci.type
  forallTelescope ty fun xs body => do
    unless xs.size ≥ 2 do throwError "{c}: not of the form ∀ V [SetTheory V], P"
    let go : PM String := do
      introBinders (xs.extract 2 xs.size).toList #[] fun bs => do
        let P ← lP body
        let pf ← coerce (← lPf (mkAppN v xs).headBeta) P
        let (S, pfS) := wrapBinders bs P pf.pf
        -- An unused nullary truth parameter has no representation argument
        -- in the conclusion. Specialize its proof to truth instead of leaving
        -- an uninferable regular parameter at every citation.
        let pfS := bs.foldl (init := pfS) fun text b => match b with
          | .schema p false none => if S.vars.contains p then text else renameTok text p "tru"
          | _ => text
        let aux ← (← read).aux.get
        return String.join (aux.toList.map (· ++ "\n\n")) ++
          s!"theorem {mm0Name c}{declBinders S bs}:\n  $ {S} $ =\n'(trud {pfS});"
    let dbg := (← IO.getEnv "LOWER_DEBUG") == some "1"
    (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[], auxBase := mm0Name c, debugSplit := dbg }).run' 0

end Lower
