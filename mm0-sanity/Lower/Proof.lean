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
  /-- schematic variables: a predicate or function on `V` (with the bound
  variable it depends on), or a proposition variable -/
  schemas : List (FVarId × String × Option String) := []
  /-- the class parameters of a definition being lowered -/
  cvars : List (FVarId × String) := []
  hyps : Array (FVarId × M) := #[]

abbrev PM := ReaderT PCtx (StateRefT Nat MetaM)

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

/-- Is a theorem generic in a function or predicate on `V` (a binder of
function type that is not a hypothesis)? Such theorems are inlined at each use. -/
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

def classHeads : List String := ["cv", "upc", "unc", "pwc", "gch", "ab", "imgc", "ifc", "sbs"]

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
  | .app f as, x, r => .app f (as.map (M.subst · x r))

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

mutual
partial def lP (e : Expr) : PM M := do
  let e := (← instantiateMVars e).headBeta
  let r := (← read).cache
  if let some m := (← r.get)[(cacheKey e, true)]? then return m
  let m ← lPRaw e
  r.modify (·.insert (cacheKey e, true) m)
  return m

partial def lC (e : Expr) : PM M := do
  let e := (← instantiateMVars e).headBeta
  let r := (← read).cache
  if let some m := (← r.get)[(cacheKey e, false)]? then return m
  let m ← lCRaw e
  r.modify (·.insert (cacheKey e, false) m)
  return m

partial def lPRaw (e : Expr) : PM M := do
  let e := (← instantiateMVars e).headBeta
  match e with
  | .mdata _ b => lP b
  | .forallE n ty body bi =>
    if ← isV ty then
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
  match fn, args.size with
  | .const ``True _, 0 => return wtru
  | .const ``False _, 0 => return wfal
  | .const ``Not _, 1 => return wn (← lP args[0]!)
  | .const ``And _, 2 => return wa (← lP args[0]!) (← lP args[1]!)
  | .const ``Or _, 2 => return wo (← lP args[0]!) (← lP args[1]!)
  | .const ``Iff _, 2 => return wb (← lP args[0]!) (← lP args[1]!)
  | .const ``Eq _, 3 =>
    if ← isV args[0]! then return wceq (← lC args[1]!) (← lC args[2]!)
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
  | .const ``Exists _, 2 =>
    lambdaTelescope args[1]! fun xs body => do
      let #[x] := xs | throwError "Exists of a non-unary lambda: {e}"
      let nm ← freshP (baseName (← x.fvarId!.getUserName))
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        return wex nm (← lP body)
  | .const `ConLeche.SetTheory.Mem _, 4 => return wcel (← lC args[2]!) (← lC args[3]!)
  | .const `ConLeche.IsTGUniverse _, 3 =>
    -- the fourth clause quantifies over a Lean function; `tg.mm0`'s `wtgu`
    -- states the same with the bijection as a set of pairs (`weqnt`).
    -- `wtgu` takes the set, not its class
    match ← lC args[2]! with
    | .app "cv" [.var u] => return .app "wtgu" [.var u]
    | C => throwError "IsTGUniverse of a compound class {C}"
  | .fvar id, 0 =>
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
    let sub := fun (ctx : PCtx) => { ctx with V := xs[0]!, sets := [], props := pvs, schemas := sch, hyps := #[], cvars := cvs, cache }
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
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .mdata _ b => lC (mkAppN b args)
  | .fvar id =>
    if let some X := (← read).cvars.lookup id then
      unless args.isEmpty do throwError "applied class parameter: {e}"
      return .var X
    if args.size == 1 then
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
    lambdaTelescope args[1]! fun xs body => do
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
  | "iff" => "bieqd" | "wcel" => "wceleqd" | "eqs" => "eqseqd"
  | "upc" => "upceqd" | "unc" => "unceqd" | "pwc" => "pwceqd" | "gch" => "gcheqd" | "ifc" => "ifceqd"
  | _ => none

/-- The congruence lemma of a term, including the lowered definitions
(`derive-eq` names them `{name}eqd`). -/
def eqdForM (f : String) : IO (Option String) := do
  if let some l := eqdFor f then return some l
  if let some d := (← defRegistry.get).byName[f]? then
    if d.params.size > 0 then return some s!"{f}eqd"
  return none

def isClass : M → Bool
  | .app f _ => classHeads.contains f || f.startsWith "dc_"
  -- schematic class variables are named `F…` (`introBinders`); set variables
  -- only occur under `cv`
  | .var n => n.startsWith "F"

mutual
/-- One reduction step of a substitution `[t / y] B` or `S[t / y] B` whose body
is concrete (or which substitutes `y` for itself): the result, and a closed
proof of `P <-> result` (or `P == result`). A body that is a schematic
variable cannot be reduced. -/
partial def sbStep (P : M) : PM (Option (M × String)) := do
  match P with
  | .app "sb" [.var t, .var y, B] =>
    if t == y then return some (B, s!"(!! sbid {y})")
    if B matches .var _ then return none
    let Bt := B.subst y (cv t)
    let e ← eqv [(y, cv t, "cveq")] B Bt
    return some (Bt, s!"(! sbe {y} {t} $ {B} $ $ {Bt} $ {e})")
  | .app "sbs" [.var t, .var y, B] =>
    if t == y then return some (B, s!"(!! sbsid {y})")
    if B matches .var _ then return none
    let Bt := B.subst y (cv t)
    let e ← eqv [(y, cv t, "cveq")] B Bt
    return some (Bt, s!"(! sbsie {y} {t} $ {B} $ $ {Bt} $ {e})")
  | _ => return none

/-- Unfold a lowered definition. -/
partial def unfoldDef (P : M) : PM (Option M) := do
  let .app f as := P | return none
  let some d := (← defRegistry.get).byName[f]? | return none
  let B := d.inst as
  -- the declared dummy names: mm0-rs unfolds a definition with them
  return some B

/-- A congruence lemma, with the bound arguments of a lowered definition named
(`derive-eq` binds them; mm0-rs cannot infer them). -/
partial def boundNames (f : String) (as : List M) (l : String) : String :=
  if f.startsWith "dc_" || f.startsWith "dw_" then
    let bs := as.filterMap fun a => match a with | .var v => if isBoundArg v then some v else none | _ => none
    if bs.isEmpty then l else s!"!! {l} {" ".intercalate bs}"
  else l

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
partial def eqv (s : List (String × M × String)) (P Q : M) : PM String := do
  if P == Q && (P.vars.all fun v => !(s.any (·.1 == v))) then
    return if isClass P then "eqsidd" else "biidd"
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
    if y != y' || p0 != p1 then throwError "eqv: {P} vs {Q}"
    return s!"(!! sbceqd {y} {← eqv s A B})"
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
  | .app "wtgu" [.var x], .app "wtgu" [.var y] =>
    if x == y then return "biidd"
    match s.find? (·.1 == x) with
    | some (_, .app "cv" [.var u], p) =>
      if u != y then throwError "eqv: {P} vs {Q}"
      -- `wtgueq` is derived in the bridge: `a = b -> (wtgu a <-> wtgu b)`
      let eq := if p == "cveq" then s!"(syl (!! cvinj {x} {y}) cveq)" else s!"(syl cvinj {p})"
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
      let pairs := (as.zip bs).filter fun (a, _) => match a with
        | .var v => !((f.startsWith "dc_" || f.startsWith "dw_") && isBoundArg v)
        | _ => true
      let ps ← pairs.mapM fun (a, b) => eqv s a b
      return s!"({boundNames f as l} {" ".intercalate ps})"
    | none => throwError "eqv: no congruence lemma for {f}"
  | _, _ => throwError "eqv: {P} vs {Q}"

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
        return s!"(! issetqi $ {C} $ $ {B} $ eqsid {← issetPf B w})"
    issetPfBase C w
  | _ => issetPfBase C w

partial def issetPfBase (C : M) (w : String := "") : PM String := do
  match C with
  -- a schematic function's value: by its sethood hypothesis
  | .app "sbs" [.var t, .var y, .var F] => return s!"(! sbsset {y} {t} $ {F} $ h{F})"
  | .app "upc" [A, B] => return s!"(ax_mp (ax_mp upcsetc {← issetPf A}) {← issetPf B})"
  | .app "unc" [A] => return s!"(ax_mp uncsetc {← issetPf A})"
  | .app "gch" [_] => do
    let w' ← if w.isEmpty then freshP "w" else pure w
    return s!"(!! ax_gch1 {w'})"
  | .app "pwc" [A] => return s!"(ax_mp pwcsetc {← issetPf A})"
  | .app "ifc" [_, A, B] => return s!"(ax_mp (ax_mp ifcset {← issetPf A}) {← issetPf B})"
  | .app "imgc" [_, _, A] => return s!"(ax_mp imgcset {← issetPf A})"
  | _ => throwError "isset: unsupported class {C}"

end

/-! ## Proofs -/

/-- A theorem's binder, as lowered. -/
inductive BInfo where
  /-- a set: `A. x` in the statement -/
  | set (x : String)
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
    if ← isV t then
      let nm ← freshP (baseName n)
      withReader (fun c => { c with sets := (id, nm) :: c.sets }) do
        introBinders xs (acc.push (.set nm)) k
    else if t.isProp then
      let p ← freshP "P"
      withReader (fun c => { c with schemas := (id, p, none) :: c.schemas }) do
        introBinders xs (acc.push (.schema p false none)) k
    else if t.isForall && !(← Meta.isProp t) then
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
    | .hyp T => (wi T s, s!"(exp {p})")
    | .schema .. => (s, p)

/-- The binder declarations of a theorem with statement `S`. -/
def declBinders (S : M) (bs : Array BInfo) : String :=
  let bnd := (binders S).eraseDups
  let b := if bnd.isEmpty then "" else s!" \{{" ".intercalate bnd}: nat}"
  let b := bs.foldl (init := b) fun acc bi => match bi with
    | .schema p cls dep =>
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

/-- con-leche theorems whose MM0 proofs are written by hand in
`settheory/bridge.mm1` (under their lowered statement), not lowered. -/
def handPorted : List Name := [`ConLeche.SetTheory.empty_exists]

/-- The MM0 name of a con-leche theorem. -/
def mm0Name (c : Name) : String :=
  "cl_" ++ ((c.toString.replace "ConLeche.SetTheory." "").replace "." "_")

mutual
/-- Instantiate a proof of `G -> A. x P` at the term `t : V`. -/
partial def inst (p : Pf) (x : String) (P : M) (t : Expr) : PM Pf := do
  try inst' p x P t catch ex => throwError "instantiating {x} in {P}: {ex.toMessageData}"

partial def inst' (p : Pf) (x : String) (P : M) (t : Expr) : PM Pf := do
  let C ← lC t
  match C with
  | .app "cv" [.var y] =>
    let e ← eqv [(x, C, "cveq")] P (P.subst x C)
    return { stmt := P.subst x C, pf := s!"(syl (!! eale {x} {e}) {p.pf})" }
  | _ =>
    let w ← freshP "w"
    let Pw := P.subst x (cv w)
    let ew ← eqv [(x, cv w, "cveq")] P Pw
    let e2 ← eqv [(w, C, "id")] Pw (P.subst x C)
    let step := s!"(mpbid (anwr {e2}) (anwl (syl (!! eale {x} {ew}) {p.pf})))"
    return { stmt := P.subst x C, pf := s!"(mpi {← issetPf C w} (!! eexda {w} {step}))" }

/-- Apply a lowered proof to Lean arguments. -/
partial def applyArgs (p : Pf) : List Expr → PM Pf
  | [] => return p
  | a :: as => do
    match p.stmt with
    | .app f _ =>
      if f.startsWith "dc_" || f.startsWith "dw_" then
        if let some S' ← unfoldDef p.stmt then
          return ← applyArgs { p with stmt := S' } (a :: as)
      applyArgs1 p a as
    | _ => applyArgs1 p a as

partial def applyArgs1 (p : Pf) (a : Expr) (as : List Expr) : PM Pf := do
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
partial def existsElim (major : Pf) (minor : Expr) : PM Pf := do
  let .app "ex" [.var x, P] := major.stmt | throwError "∃-elimination of {major.stmt}"
  lambdaTelescope minor fun ys body => do
    let #[a, h] := ys | throwError "∃-elimination minor premise: {minor}"
    let y ← freshP (baseName (← a.fvarId!.getUserName))
    let T := P.rename x y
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

partial def lPf (e : Expr) : PM Pf := do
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
  let args := bound ++ (sch.reverse.map fun (_, p, _) => s!"$ {p} $") ++ hyps.map (·.2)
  return { stmt := r.stmt, pf := s!"(! {name} {" ".intercalate args})" }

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
    if ← isV ty then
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
    let ph ← lPf h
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
  -- over-applied eliminators (the motive is a function type): split at the arity
  let arity : Option Nat := match c with
    | ``Eq.ndrec | ``Eq.rec | ``Or.casesOn | ``Or.elim | ``Exists.casesOn | ``Exists.elim
    | ``And.casesOn | ``Eq.mpr | ``Eq.mp | ``False.elim | ``absurd | ``id | ``Iff.mp | ``Iff.mpr
    | ``And.left | ``And.right
    | ``Classical.choose_spec => some (match c with
      | ``Eq.ndrec | ``Eq.rec | ``Or.casesOn | ``Or.elim => 6
      | ``Exists.casesOn | ``Exists.elim | ``And.casesOn => 5
      | ``Eq.mpr | ``Eq.mp | ``absurd | ``Iff.mp | ``Iff.mpr => 4
      | ``And.left | ``And.right => 3
      | ``Classical.choose_spec => 3
      | _ => 2)
    | _ => none
  -- under-applied introduction rules (used as functions): eta-expand
  let fullArity : Option Nat := match c with
    | ``Or.inl | ``Or.inr => some 3 | ``And.intro | ``Iff.intro | ``Exists.intro => some 4
    | ``id => some 2 | _ => none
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
  | ``Exists.intro, 4 =>
    let P ← lP (← inferType e)
    let .app "ex" [.var x, Q] := P | throwError "Exists.intro: {P}"
    let ph ← lPf (a 3)
    let C ← lC (a 2)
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
    let p ← lPf (a 2)
    let .app "an" [x, _] := p.stmt | throwError "And.left"
    return { stmt := x, pf := s!"(syl anl {p.pf})" }
  | ``And.right, 3 =>
    let p ← lPf (a 2)
    let .app "an" [_, y] := p.stmt | throwError "And.right"
    return { stmt := y, pf := s!"(syl anr {p.pf})" }
  | ``And.casesOn, 5 =>
    let p ← lPf (a 3)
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
    let p ← lPf (a 3)
    let .app "or" [x, y] := p.stmt | throwError "Or.casesOn of {p.stmt}"
    let r1 ← withHyps (a 4) [x] pure
    let r2 ← withHyps (a 5) [y] pure
    let r2 ← coerce r2 r1.stmt
    return { stmt := r1.stmt, pf := s!"(mpd {p.pf} (eord (exp {r1.pf}) (exp {r2.pf})))" }
  | ``Or.elim, 6 =>
    let p ← lPf (a 3)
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
    if ← isV (a 0) then let C ← lC (a 1); return { stmt := wceq C C, pf := "eqsidd" }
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
    let .app "ifc" [C, _, _] := L | throwError "{c}: {L}"
    let hc ← coerce hc (if pos then C else wn C)
    let _ := R
    return { stmt := S, pf := s!"(syl {if pos then "ifpos" else "ifneg"} {hc.pf})" }
  | ``ite_eq_left_of_eq_true, 6 =>
    let h ← lPf (a 5)
    let S ← lP (← inferType e)
    return { stmt := S, pf := s!"(syl ifpos (mpbird {h.pf} (a1i itru)))" }
  | ``eq_true, 2 =>
    let h ← lPf (a 1)
    return { stmt := wb h.stmt wtru, pf := s!"(sylc bi3 (a1i (a1i itru)) (syl ax_1 {h.pf}))" }
  | ``of_eq_true, 2 =>
    let h ← lPf (a 1)
    let .app "iff" [P, _] := h.stmt | throwError "of_eq_true of {h.stmt}"
    return { stmt := P, pf := s!"(mpbird {h.pf} (a1i itru))" }
  | ``eq_self, 2 =>
    if ← isV (a 0) then
      let A ← lC (a 1)
      return { stmt := wb (wceq A A) wtru, pf := "(a1i (ibii (a1i itru) (a1i eqsid)))" }
    let P ← lP (a 1)
    return { stmt := wb (wb P P) wtru, pf := "(a1i (ibii (a1i itru) (a1i biid)))" }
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
    | .app "eqs" [x, _], .app "eqs" [_, z] => return { stmt := wceq x z, pf := s!"(eqstrd {p.pf} {q.pf})" }
    | .app "iff" [x, _], .app "iff" [_, z] => return { stmt := wb x z, pf := s!"(bitrd {p.pf} {q.pf})" }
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
    return { stmt := P1.subst x E, pf := s!"(mpi (!! ax_gch1 {y}) (!! eexda {y} {step}))" }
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
    let h ← lPf (a 5)
    let (S, T) ← match h.stmt with
      | .app "eqs" [S, T] | .app "iff" [S, T] => pure (S, T)
      | s => throwError "congrArg of {s}"
    lambdaTelescope (← etaExpand (a 4)) fun xs body => do
      let #[x] := xs | throwError "congrArg of a non-unary function {a 4} : {← inferType (a 4)}"
      let nm ← freshP "w"
      let isSet ← isV (a 0)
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
    let .app "eqs" [S, T] := h.stmt | throwError "{c} of {h.stmt}"
    lambdaTelescope (a 2) fun xs body => do
      let x := xs[0]!
      let nm ← freshP "w"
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
          mathArgs := mathArgs.push s!"$ {m} $"
          if let (true, some y) := (isCls, dep) then hypArgs := hypArgs.push s!"(!! ax_gen {y} {← issetPf m})"
        | _ => others := others.push arg
      let bnd := (binders S0).eraseDups
      let pf := s!"(a1i (! {mm0Name c} {" ".intercalate (bnd ++ mathArgs.toList ++ hypArgs.toList)}))"
      applyArgs { stmt := S, pf } (others.toList ++ rest.drop bs.size)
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
      applyArgs p (args.extract 2 args.size).toList
    else match ← deltaExpand? e with
      -- a definition (a `match` auxiliary, …): expand it
      | some e' => lPf e'
      | none => throwError "unsupported constant {c} with {args.size} arguments"

/-- A proof of `G -> (B[S] <-> B[T])` from `hp : G -> S == T`, where `B`
mentions the variable `x` (as `cv x`). -/
partial def eqvRewrite (S T : M) (hp : String) (B : M) (x : String) : PM String := do
  -- eqv with the substitution read as `cv x == T` after instantiating `x := S`
  -- is the same as proving `B[S] <-> B[T]` by congruence from `S == T`
  eqvCong S T hp (B.subst x S) (B.subst x T)

/-- Congruence: `G -> (P <-> Q)` where `Q` is `P` with some occurrences of the
class `S` replaced by `T`, from `hp : G -> S == T`. -/
partial def eqvCong (S T : M) (hp : String) (P Q : M) : PM String := do
  if P == Q then return if isClass P then "eqsidd" else "biidd"
  if P == S && Q == T then return hp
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
      let pairs := (as.zip bs).filter fun (a, _) => match a with
        | .var v => !((f.startsWith "dc_" || f.startsWith "dw_") && isBoundArg v)
        | _ => true
      let ps ← pairs.mapM fun (a, b) => eqvCong S T hp a b
      return s!"({boundNames f as l} {" ".intercalate ps})"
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
    (go { V := xs[0]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[], auxBase := mm0Name c }).run' 0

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
        let aux ← (← read).aux.get
        return String.join (aux.toList.map (· ++ "\n\n")) ++
          s!"theorem {mm0Name c}{declBinders S bs}:\n  $ {S} $ =\n'(trud {pfS});"
    let dbg := (← IO.getEnv "LOWER_DEBUG") == some "1"
    (go { V := xs[0]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[], auxBase := mm0Name c, debugSplit := dbg }).run' 0

end Lower
