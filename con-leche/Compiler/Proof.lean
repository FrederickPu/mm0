import Compiler.Basic
import Compiler.Recursor
import Compiler.Model
import Compiler.Finite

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

namespace Compiler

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
  /-- Exact source data fields represented by explicit graph parameters. -/
  modelFields : Array ModelField := #[]
  /-- Source proof projections supplied by the model contract. -/
  modelLaws : Array ModelLaw := #[]
  /-- Complete represented-field premises, including graph typing. -/
  modelContracts : Array (Nat × FVarId × M) := #[]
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
  /-- Closed pointwise typing premises for expression-template parameters. -/
  schemaContracts : List (String × M) := []
  /-- Active finite case views for proof-only deep beta conversions. -/
  finiteProofViews : List FiniteView := []
  /-- Existential function witnesses represented by a set of ordered pairs.
  Proof elimination installs these only with checked graph laws. -/
  graphFunctions : List (FVarId × String) := []
  /-- the class parameters of a definition being lowered -/
  cvars : List (FVarId × String) := []
  hyps : Array (FVarId × M) := #[]

abbrev PM := ReaderT PCtx (StateRefT Nat MetaM)

/-- Set only by proof scheduling after the checked Nat prelude is emitted. -/
initialize natPreludeAvailable : IO.Ref Bool ← IO.mkRef false

/-- Source primitives with checked bridge implementations. Their source
proofs are leaves when determining a declaration's model-field dependencies. -/
def handPorted : List Name := [`ConLeche.SetTheory.empty_exists]

def freshP (base : String := "v") : PM String :=
  modifyGet fun n => (s!"{base}{n}", n + 1)

def PCtx.G (c : PCtx) : M := c.hyps.foldl (fun g (_, h) => wa g h) wtru

/-- The projection of `G` onto the hypothesis `k` places from the end. -/
def proj : Nat → String
  | 0 => "anr"
  | k + 1 => s!"(anwl {proj k})"

/-- Carry every schema premise actually used by an extracted proof. -/
def schemaProofPremises (_ctx : PCtx) (schemas : List (FVarId × String × Option String))
    (proof : String) : List (String × String) :=
  schemas.flatMap fun (_,name,dep) =>
    let sethood := match dep with
      | some y => if name.startsWith "F" && (proof.splitOn s!"h{name}").length > 1 then
          [(s!" (h{name}: $ {wal y (.app "isset" [.var name])} $)",s!"h{name}")] else []
      | none => []
    sethood

def isV (ty : Expr) : PM Bool := do
  let c ← read
  if ty == c.V then return true
  isDefEq ty c.V

/-- Lean's Nat is represented by finite ordinals, not the whole MM0 nat sort. -/
def isNat (ty : Expr) : PM Bool := isDefEq ty (mkConst ``Nat)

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
  /-- Extra graph parameters captured by a source definition. -/
  modelFields : Array Nat := #[]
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
  | .app "sbsc" [.var y, A, F] => binders A ++ y :: binders F
  | .app "imgc" [.var y, F, A] => y :: binders F ++ binders A
  | .app "nrc" [.var n, .var r, F, Z, C] =>
    n :: r :: (binders F ++ binders Z ++ binders C)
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

def classHeads : List String := ["cv", "upc", "unc", "pwc", "gch", "ab", "imgc", "ifc", "sbs", "sbsc", "nzc", "nsc", "nomc", "nrc"]

/-- Substitute `r` for the variable `x` (as `cv x`, and as a bare variable). -/
def freshSubstitutionName (stem : String) (avoid : List String) : String :=
  let choices := (List.range (avoid.length + 1)).map fun i => stem ++ "sub" ++ toString i
  (choices.find? fun name => !avoid.contains name).getD (stem ++ "sub" ++ toString (avoid.length + 1))

partial def M.subst : M → String → M → M
  | .app "nrc" [.var n,.var r,F,Z,C], x, t =>
    let bodyVars := F.vars ++ Z.vars ++ C.vars
    if !bodyVars.contains x then .app "nrc" [.var n,.var r,F,Z,C] else
    let avoid := bodyVars ++ t.vars ++ [x,n,r]
    let n' := if t.vars.contains n then freshSubstitutionName n avoid else n
    let r' := if t.vars.contains r then freshSubstitutionName r (n' :: avoid) else r
    let F' := if n == n' then F else M.subst F n (cv n')
    let F' := if r == r' then F' else M.subst F' r (cv r')
    .app "nrc" [.var n',.var r',
      if x == n || x == r then F' else M.subst F' x t,
      M.subst Z x t,M.subst C x t]
  -- a compound class into `[t / y] p`: class substitution `sbc`
  | .app "sb" [.var t, y, p], x, r =>
    if t == x then (match r with
      | .app "cv" [v] => .app "sb" [v, y, p]
      | _ => .app "sbc" [y, r, p])
    else .app "sb" [.var t, y, M.subst p x r]
  | .app "sbs" [.var t, .var y, F], x, r =>
    let F' := if x == y then F else M.subst F x r
    if t == x then
      match r with
      | .app "cv" [v] => .app "sbs" [v, .var y, F']
      | _ =>
        let z := freshSubstitutionName "arg" (F'.vars ++ r.vars ++ [x,y,t])
        .app "sbsc" [.var z, r, .app "sbs" [.var z, .var y, F']]
    else .app "sbs" [.var t, .var y, F']
  | .app "sbsc" [.var y, A, F], x, r =>
    let y' := if r.vars.contains y then
      freshSubstitutionName "arg" (A.vars ++ F.vars ++ r.vars ++ [x,y]) else y
    let F' := if y == y' then F else M.subst F y (cv y')
    .app "sbsc" [.var y', M.subst A x r,
      if x == y then F' else M.subst F' x r]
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
  | .app "sbsc" [.var x, A, F] => do
    let y ← fresh x
    return .app "sbsc" [.var y, ← M.freshen fresh A,
      ← M.freshen fresh (M.rename x y F)]
  | .app "nrc" [.var n, .var r, F, Z, C] => do
    let n' ← fresh n
    let r' ← fresh r
    return .app "nrc" [.var n', .var r',
      ← M.freshen fresh ((F.rename n n').rename r r'),
      ← M.freshen fresh Z, ← M.freshen fresh C]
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
  let e := headBetaNF (← instantiateMVars e)
  unless ← Meta.isProp e do
    throwError "unsupported logical input; a proposition is required, got a value of type {← inferType e}"
  let r := (← read).cache
  if let some m := (← r.get)[(cacheKey e, true)]? then return m
  let m ← lPRaw e
  r.modify (·.insert (cacheKey e, true) m)
  return m

partial def lC (e : Expr) : PM M := do
  let e := headBetaNF (← instantiateMVars e)
  -- Prop has two connected views. In value position use the source's actual
  -- truth-value constructors; never use a formula variable as a class value.
  if e.isProp then
    return ← sourceValue `ConLeche.SetTheory.univZero #[]
  if ← Meta.isType e then
    if (← whnf e).isProp then return ← sourceValue `ConLeche.SetTheory.univZero #[]
    if let some carrier ← finiteCarrier? e then return carrier
  let ty ← whnf (← inferType e)
  if ty.isProp then
    if let .fvar id := e then
      if let some p := (← read).propValues.lookup id then return cv p
    if e.isAppOfArity ``Classical.choose 3 then return ← lCRaw e
    if let some view ← sourceIotaView? e then return ← lC view.value
    if let some value ← finiteRecursorValue? e then return value
    return ← sourceValue `ConLeche.SetTheory.truthVal #[e]
  if ← isProof e then
    -- Validate the proposition before erasing its proof; unsupported data in
    -- the proposition cannot bypass the representation boundary.
    let _ ← lP ty
    return ← sourceValue `ConLeche.SetTheory.pt #[]
  unless (← isV ty) || (← isNat ty) || ty.isForall || (← finiteData? ty).isSome do
    throwError "unsupported source value type; a deep representation is required: {ty}"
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

/-- Instantiate the ordinary lowered source definition on already represented
mathematical arguments. Used for application of a represented model-field graph. -/
partial def sourceOperation (name : Name) (args : List M) : PM M := do
  let info ← getConstInfo name
  let levels ← mkFreshLevelMVars info.numLevelParams
  let some definition ← ensureDef name levels | throwError "source operation cannot be represented: {name}"
  unless args.length == definition.params.size do
    throwError "source operation argument shape is unsupported: {name}"
  return .app definition.name args

/-- Evaluate a source-backed finite carrier view. The semantic equality and
all payload views are checked by the kernel before their expressions are used. -/
partial def finiteView? (type : Expr) : PM (Option FiniteView) := do
  let some spec ← finiteData? type | return none
  let c ← read
  let some inst := c.setTheory | throwError "source instance unavailable for inductive interpretation"
  return some (← finiteView spec c.V inst)

partial def finiteCarrier? (type : Expr) : PM (Option M) := do
  let some view ← finiteView? type | return none
  return some (← lC view.carrier.lowering)

/-- The sole computational payload of a supported constructor consists of
source proof points; its original proof arguments are still type-validated. -/
partial def finiteConstructor? (e : Expr) : PM (Option M) := do
  let .const name _ := e.getAppFn | return none
  let some (.ctorInfo ctor) := (← getEnv).find? name | return none
  let some view ← finiteView? (← inferType e) | return none
  let args := e.getAppArgs
  unless args.size == ctor.numParams + ctor.numFields do return none
  for proof in args.extract ctor.numParams args.size do
    unless ← Meta.isProof proof do throwError "constructor payload requires a generic data-field representation"
    let _ ← lP (← inferType proof)
  return some (← lC view.constructors[ctor.cidx]!.lowering)

/-- Saturated recursor evaluation over a finite source carrier. Use an actual
source lamV/application value, with kernel-checked source iota branches.
Proof elimination uses the corresponding checked case/typing interface. -/
partial def finiteRecursorValue? (e : Expr) : PM (Option M) := do
  let .const name _ := e.getAppFn | return none
  let some (.recInfo recursor) := (← getEnv).find? name | return none
  let args := e.getAppArgs
  let majorIndex := recursor.getMajorIdx
  if args.size ≤ majorIndex || recursor.numIndices != 0 || recursor.numMotives != 1 then return none
  let major := args[majorIndex]!
  let some view ← finiteView? (← inferType major) | return none
  unless recursor.numMinors == view.spec.constructors.size &&
      recursor.all == [view.spec.name] do return none
  let mut cases := #[]
  for ctor in view.spec.constructors do
    let constructor := mkAppN (mkConst ctor.name view.spec.levels) view.spec.parameters
    let branch ← forallTelescopeReducing (← inferType constructor) fun proofs _ => do
      let major := mkAppN constructor proofs
      let variant := mkAppN e.getAppFn (args.set! majorIndex major)
      let some reduction ← sourceIotaView? variant
        | throwError "source recursor branch did not reduce on its constructor"
      lC reduction.value
    cases := cases.push branch
  let index ← freshP "case"
  let carrier ← lC view.carrier.lowering
  let mut body ← sourceValue `ConLeche.SetTheory.empty #[]
  for i in (List.range cases.size).reverse do
    let value ← lC view.constructors[i]!.lowering
    body := .app "ifc" [wceq (cv index) value, cases[i]!, body]
  let function ← sourceOperation `ConLeche.SetModel.lamV [.var index, carrier, body]
  return some (← sourceOperation `ConLeche.SetTheory.app [function, ← lC major])

/-- The model's graph is a coding witness. A first-class function value keeps
con-leche's lamV regimes, including the all-proof-point case. -/
partial def modelFunctionValue (field : ModelField) : PM M := do
  let n ← freshP "arg"
  let body ← sourceOperation `ConLeche.SetTheory.app [field.graph, cv n]
  sourceOperation `ConLeche.SetModel.lamV [.var n, .app "nomc" [], body]

/-- The source's Prop-universe guard for a deeply represented proposition. -/
partial def propGuard (C : M) : PM M := do
  return wcel C (← sourceValue `ConLeche.SetTheory.univZero #[])

/-- The logical observation of a deeply represented proposition value. -/
partial def propTruth (C : M) : PM M := do
  return wcel (← sourceValue `ConLeche.SetTheory.pt #[]) C

/-- Typing obligations for the source types already represented by this
ambient library slice. `none` for V means its ordinary sethood obligation is
handled separately; it does not assert a set containing all ambient values. -/
partial def sourceTypeGuard (type : Expr) (value : M) : PM (Option M) := do
  let type ← whnf type
  if ← isV type then return none
  if ← isNat type then return some (wcel value (.app "nomc" []))
  if type.isProp then return some (← propGuard value)
  if ← Meta.isProp type then return some (wcel value (← lC type))
  if let some carrier ← finiteCarrier? type then return some (wcel value carrier)
  throwError "unsupported source type; its deep typing representation is required: {type}"

/-- An MM0 function schema is an expression template, not a source function
value. Preserve the source parameter's pointwise typing contract in addition
to sethood, rather than treating every source function as V → V. -/
partial def schemaTypingContract (function : Expr) (F y : String) : PM (Option M) := do
  let type ← inferType function
  let .forallE name domain body bi := type | throwError "function schema requires a Pi type"
  withLocalDecl name bi domain fun x => do
    let domainGuard ← sourceTypeGuard domain (cv y)
    let result := body.instantiate1 x
    if result.hasFVar && result.containsFVar x.fvarId! then
      throwError "dependent function schema requires the generic deep function interface: {type}"
    let some range ← sourceTypeGuard result (.var F) | return none
    match domainGuard with
    | none => return some (wal y range)
    | some guard => return some (wal y (wi guard range))

partial def lPRaw (e : Expr) : PM M := do
  let e := headBetaNF (← instantiateMVars e)
  if let some view ← sourceIotaView? e then return ← lP view.value
  if (← whnf (← inferType e)).isProp then
    if let some value ← finiteRecursorValue? e then return ← propTruth value
  match e with
  | .mdata _ b => lP b
  | .forallE n ty body bi =>
    if (← whnf ty).isProp then
      withLocalDecl n bi ty fun P => do
        let p ← freshP "prop"
        withReader (fun c => { c with propValues := (P.fvarId!, p) :: c.propValues }) do
          return wal p (wi (← propGuard (cv p)) (← lP (body.instantiate1 P)))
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
    else if let some carrier ← finiteCarrier? ty then
      withLocalDecl n bi ty fun x => do
        let nm ← freshP "value"
        withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
          return wal nm (wi (wcel (cv nm) carrier) (← lP (body.instantiate1 x)))
    else
      unless ← Meta.isProp ty do
        throwError "unsupported quantified source type; a deep representation is required: {ty}"
      let premise ← lP ty
      withLocalDecl n bi ty fun proof =>
        withReader (fun c => { c with hyps := c.hyps.push (proof.fvarId!, premise) }) do
          return wi premise (← lP (body.instantiate1 proof))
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
  | .const ``HEq _, 4 =>
    -- Proof irrelevance applies to proofs of distinct propositions too: both
    -- are inhabited in the source typing context. Preserve validation of both
    -- propositions and kernel-check the source equality-to-True certificate.
    -- Heterogeneous DATA equality still needs the deep type interface.
    unless (← Meta.isProp args[0]!) && (← Meta.isProp args[2]!) do
      throwError "unsupported heterogeneous data equality; deep type equality is required: {e}"
    let _ ← lP args[0]!
    let _ ← lP args[2]!
    let proof ← mkAppM ``proof_irrel_heq #[args[1]!, args[3]!]
    let certificate ← mkAppM ``eq_true #[proof]
    checkWithKernel certificate
    return wtru
  | .const ``Eq _, 3 =>
    if (← isV args[0]!) || (← isNat args[0]!) then return wceq (← lC args[1]!) (← lC args[2]!)
    if (← finiteData? args[0]!).isSome then return wceq (← lC args[1]!) (← lC args[2]!)
    -- equality of propositions is the biconditional
    if (← whnf args[0]!).isProp then return wb (← lP args[1]!) (← lP args[2]!)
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
      let ty ← whnf (← inferType x)
      if ty.isProp then
        let p ← freshP "prop"
        return ← withReader (fun c => { c with propValues := (x.fvarId!, p) :: c.propValues }) do
          pure (wex p (wa (← propGuard (cv p)) (← lP body)))
      if let some carrier ← finiteCarrier? ty then
        let nm ← freshP "value"
        return ← withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
          pure (wex nm (wa (wcel (cv nm) carrier) (← lP body)))
      unless (← isV ty) || (← isNat ty) do
        throwError "unsupported existential witness type; a deep interpretation is required: {ty}"
      let nm ← freshP (baseName (← x.fvarId!.getUserName))
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        let P ← lP body
        if ← isNat (← inferType x) then
          return wex nm (wa (wcel (cv nm) (.app "nomc" [])) P)
        return wex nm P
  | .const ``Classical.choose _, 3 =>
    unless (← whnf (← inferType e)).isProp do
      throwError "a chosen non-proposition cannot be observed as a proposition: {e}"
    propTruth (← lCRaw e)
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
  let v ← etaExpand (d.value.instantiateLevelParams d.levelParams lvls)
  lambdaTelescope v fun xs body => do
    if xs.size < 2 then return none
    unless (← inferType xs[1]!).isAppOf `ConLeche.SetTheory do return none
    let mut ps : Array (String × String) := #[]
    let mut lk : Array String := #[]
    let mut cvs : List (FVarId × String) := []
    let mut pvs : List (FVarId × String) := []
    let mut sch : List (FVarId × String × Option String) := []
    for x in xs.extract 2 xs.size do
      let t ← whnf (← inferType x)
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
    let fields ← sourceFields xs[0]! xs[1]!
    let fields ← requiredModelFields c fields handPorted
    let mut modelFields := #[]
    for field in fields do
      let n := s!"FqModel{field.index}"
      ps := ps.push (n, "cls")
      modelFields := modelFields.push (← bindModelField field xs[0]! xs[1]! (.var n))
    let isProp := (← inferType body).isProp
    let cache ← IO.mkRef {}
    let sub := fun (ctx : PCtx) => { ctx with V := xs[0]!, setTheory := some xs[1]!, modelFields, modelLaws := #[], modelContracts := #[], sets := [], props := pvs, propValues := [], schemas := sch, graphFunctions := [], hyps := #[], cvars := cvs, cache }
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
    let di : DefInfo := { name, params := ps', perm := perm.toArray, leanKinds := lk, body := B, modelFields := fields.map (·.index) }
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
  for index in d.modelFields do
    let some field := (← read).modelFields.find? (·.spec.index == index)
      | throwError "source model field {index} is not represented in this declaration"
    out := out.push field.graph
  -- into MM0 order
  let perm := if d.perm.isEmpty then (List.range out.size).toArray else d.perm
  return some (perm.toList.map (out[·]!))

partial def lCRaw (e : Expr) : PM M := do
  let e := headBetaNF (← instantiateMVars e)
  if let .lit (.natVal n) := e then
    return (List.range n).foldl (fun C _ => .app "nsc" [C]) (.app "nzc" [])
  let fn := e.getAppFn
  let args := e.getAppArgs
  checkSourceApplication fn args
  if let some view ← sourceIotaView? e then return ← lC view.value
  if let some value ← finiteConstructor? e then return value
  if let some value ← finiteRecursorValue? e then return value
  let c ← read
  if let .proj `ConLeche.SetTheory _ sourceInst := fn then
    let some expected := c.setTheory | throwError "source SetTheory instance unavailable for projection"
    unless ← isDefEq sourceInst expected do
      throwError "unsupported source SetTheory instance in projection"
  for field in c.modelFields do
    if e.getAppFn.constName? == field.sourceGraph.getAppFn.constName? &&
        (← isV (← inferType e)) && (← isDefEq e field.sourceGraph) then
      return field.graph
    if e.getAppFn.constName? == field.sourceValue.getAppFn.constName? &&
        (← isV (← inferType e)) && (← isDefEq e field.sourceValue) then
      return ← modelFunctionValue field
    let fieldType ← inferType field.source
    if (← isDefEq (← inferType e) fieldType) && (← isDefEq e field.source) then
      return ← modelFunctionValue field
    if let .app function argument := e then
      if (← isDefEq (← inferType function) fieldType) && (← isDefEq function field.source) then
        return ← sourceOperation `ConLeche.SetTheory.app [field.graph, ← lC argument]
  match fn with
  | .const ``Nat.rec _ =>
    unless args.size == 4 do throwError "unsupported partial/data-overapplied Nat.rec: {e}"
    lambdaTelescope (← etaExpand args[0]!) fun indices resultType => do
      unless indices.size == 1 && (← isNat (← inferType indices[0]!)) &&
          ((← isV resultType) || (← isNat resultType) || (← finiteData? resultType).isSome) do
        throwError "data-valued Nat.rec requires an already represented scalar result type: {e}"
      lambdaTelescope (← etaExpand args[2]!) fun fields body => do
        unless fields.size == 2 do throwError "Nat.rec step must have index and previous value"
        let n ← freshP "i"
        let r ← freshP "rec"
        let F ← withReader (fun c => { c with sets :=
            (fields[1]!.fvarId!, r) :: (fields[0]!.fvarId!, n) :: c.sets }) (lC body)
        return .app "nrc" [.var n, .var r, F, ← lC args[1]!, ← lC args[3]!]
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
    if let some view ← sourceNatRecView? e then return ← lC view.value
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
    if let some view ← sourceNatProjectionView? e then return ← lC view.value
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
        | C =>
          let z ← freshP "arg"
          return .app "sbsc" [.var z, C, .app "sbs" [.var z, .var y, .var f]]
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
    unless args.size == 3 do throwError "unsupported partial Classical.choose: {e}"
    -- Select from the represented witness domain, matching the guarded
    -- existential. Nat/Prop witnesses must not range over all ambient sets.
    lambdaTelescope (← etaExpand args[1]!) fun xs body => do
      let #[x] := xs | throwError "choose of a non-unary predicate: {e}"
      let ty ← whnf (← inferType x)
      let nm ← freshP (baseName (← x.fvarId!.getUserName))
      if ty.isProp then
        return ← withReader (fun c => { c with propValues := (x.fvarId!, nm) :: c.propValues }) do
          pure (.app "gch" [.app "ab" [.var nm, wa (← propGuard (cv nm)) (← lP body)]])
      unless (← isV ty) || (← isNat ty) do
        throwError "unsupported choice witness type; a deep interpretation is required: {ty}"
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        let P ← lP body
        let P := if ← isNat ty then wa (wcel (cv nm) (.app "nomc" [])) P else P
        return .app "gch" [.app "ab" [.var nm, P]]
  | .const c _ =>
    match opTable.lookup c with
    | some t => return .app t (← (dropUnivInst args).toList.mapM lC)
    | none =>
      if (← isV (← inferType e)) || (← isNat (← inferType e)) then
        if let some view ← sourceNatRecView? e then return ← lC view.value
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

/-- Proof-recursion motives may quantify over proof witnesses that occur only
inside the owner's checked logical normalizations (for example proof HEq).
Open such binders in their actual typed context and retain their propositions
as implication premises. Ordinary data binders still use sourceTypeGuard. -/
partial def lowerProofType (type : Expr) : PM M := do
  let type ← Lean.Core.betaReduce type
  match type with
  | .mdata _ body => lowerProofType body
  | .letE _ _ value body _ => lowerProofType (body.instantiate1 value)
  | .forallE name domain body info =>
    withLocalDecl name info domain fun x => do
      if ← Meta.isProp domain then
        let premise ← lowerProofType domain
        let result ← withReader (fun ctx => {ctx with hyps := ctx.hyps.push (x.fvarId!,premise)}) do
          lowerProofType (body.instantiate1 x)
        return wi premise result
      let binder ← freshP (baseName name)
      let guard ← sourceTypeGuard domain (cv binder)
      let result ← withReader (fun ctx => {ctx with
          sets := if domain.isProp then ctx.sets else (x.fvarId!,binder) :: ctx.sets,
          propValues := if domain.isProp then (x.fvarId!,binder) :: ctx.propValues else ctx.propValues,
          hyps := match guard with | some p => ctx.hyps.push (x.fvarId!,p) | none => ctx.hyps }) do
        lowerProofType (body.instantiate1 x)
      return wal binder (match guard with | some p => wi p result | none => result)
  | _ => lP type

/-- The congruence lemma (deduction form, one hypothesis per argument) of an
MM0 term. -/
def eqdFor : String → Option String
  | "im" => "imeqd" | "not" => "noteqd" | "an" => "aneqd" | "or" => "oreqd"
  | "iff" => "bieqd" | "wcel" => "wceleqd" | "eqs" => "eqseqd" | "eq" => "eqeqd"
  | "upc" => "upceqd" | "unc" => "unceqd" | "pwc" => "pwceqd" | "gch" => "gcheqd" | "ifc" => "ifceqd"
  | "wel" => "weleqd" | "sss" => "ssseqd" | "weqnt" => "weqnteqd"
  | "wtgu" => "wtgueqd"
  | "wkp" => "wkpeqd" | "wsng" => "wsngeqd" | "wupr" => "wupreqd"
  | "nsc" => "nsceqd" | "nindc" => "nindceqd"
  | "nrc" => "nrceqd" | "nrtrace" => "nrtraceeqd"
  | "nrfun" => "nrfuneqd" | "nrval" => "nrvaleqd"
  | "ngraph" => "ngrapheqd"
  | "sbsc" => "sbsceqd"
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
  | .app "sbsc" [.var y,.app "cv" [.var a],F] =>
    let Q := M.app "sbs" [.var a,.var y,F]
    return some (Q,s!"\{(!! sbsc_cv {y}) : $ {wceq P Q} $}")
  | .app "sbsc" [.var y,A,F] =>
    if F matches .var _ then return none
    if let .app "sbs" [.var a,_,.var _] := F then
      if a == y then return none
    if let some (F',proof) ← sbStep F then
      let Q := M.app "sbsc" [.var y,A,F']
      return some (Q,s!"(trud (!! sbsceqd {y} eqsidd (a1i {proof})))")
    let Q := F.subst y A
    let equality ← eqv [(y,A,"id")] F Q
    return some (Q,s!"\{(!! sbsc_eval_core {y} {← issetPf A} {equality}) : $ {wceq P Q} $}")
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
  | .app "sbc" [.var x,C,B@(.app connective _)] =>
    -- Atomic concrete formulas have a direct checked class-substitution
    -- evaluation. Keep schematic bodies opaque to avoid unfolding their
    -- implicit dependencies as if they were ordinary syntax variables.
    unless ["eqs","wcel"].contains connective do return none
    if (← read).schemas.any (fun (_,name,_) => B.vars.contains name) then return none
    let Q := B.subst x C
    let conversion ← eqv [(x,C,"id")] B Q
    return some (Q,s!"(!! sbceval {x} {← issetPf C} {conversion})")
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
  let registry ← defRegistry.get
  let bs := if f == "sbsc" then
      as.take 1 |>.filterMap fun a => match a with | .var v => some v | _ => none
    else if f == "nrc" || f == "nrtrace" then
      as.take 2 |>.filterMap fun a => match a with | .var v => some v | _ => none
    else match registry.byName[f]? with
    | some d => (d.params.toList.zip as).filterMap fun ((_, k), a) =>
      if k == "bnd" then match a with | .var v => some v | _ => none else none
    | none =>
      if f.startsWith "dc_" || f.startsWith "dw_" then
        as.filterMap fun a => match a with | .var v => if isBoundArg v then some v else none | _ => none
      else []
  return if bs.isEmpty then l else s!"!! {l} {" ".intercalate bs}"

/-- Proof-side metadata for the fixed recursion library. -/
partial def recursionBound (f : String) (i : Nat) : Bool :=
  ((f == "nrc" || f == "nrtrace") && i < 2) || (f == "sbsc" && i == 0)

partial def recursionNative (f : String) (i : Nat) : Bool :=
  f == "ngraph" || f == "nrfun" || f == "nrval" || (f == "nrtrace" && i ≥ 4)

/-- Checked exposure of fixed recursion expressions for alpha conversion and
substitution. Each returned body is pinned to the library's open theorem. -/
partial def recursionUnfold (P : M) : PM (Option (M × String)) := do
  match P with
  | .app "nrc" [.var n,.var r,F,Z,C] =>
    let v ← freshP "rv"; let N ← freshP "rN"; let G ← freshP "rG"
    let trace := M.app "nrtrace" [.var n,.var r,F,Z,.var N,.var G]
    let value := M.app "nrval" [.var G,.var N,.var v]
    let predicate := wex N (wa (wceq (cv N) C) (wex G (wa trace value)))
    let Q := M.app "ifc" [wcel C (.app "nomc" []),.app "gch" [.app "ab" [.var v,predicate]],.app "nzc" []]
    return some (Q,s!"\{(!! nrc_open {n} {r} {v} {N} {G}) : $ {wceq P Q} $}")
  | .app "nrtrace" [.var n,.var r,F,Z,.var N,.var G] =>
    let k ← freshP "rk"; let a ← freshP "ra"; let b ← freshP "rb"
    let s ← freshP "rs"; let z ← freshP "rz"; let v ← freshP "rv"
    let value (k a : String) := M.app "nrval" [.var G,.var k,.var a]
    let zero := wex z (wex v (wa (wa (wceq (cv z) (.app "nzc" [])) (wceq (cv v) Z)) (value z v)))
    let next := M.app "sbs" [.var k,.var n,.app "sbs" [.var a,.var r,F]]
    let body := wi (wceq (cv s) (.app "nsc" [cv k])) (wi (value k a) (wi (value s b) (wceq (cv b) next)))
    let step := wal k (wi (.app "wel" [.var k,.var N]) (wal a (wal b (wal s body))))
    let Q := wa (wa (.app "nrfun" [.var N,.var G]) zero) step
    return some (Q,s!"\{(!! nrtrace_open {n} {r} {k} {a} {b} {s} {z} {v}) : $ {wb P Q} $}")
  | _ => return none

/-- Extract a closed checked assertion, including an explicit ambient
antecedent when needed, to keep data-recursion proofs within the binder limit. -/
partial def saveNrcProof (statement : M) (proof : String) : PM String := do
  let ctx ← read
  let vars := statement.vars.eraseDups
  let schemas := ctx.schemas.reverse.filter fun (_,name,_) => vars.contains name
  let names := schemas.map (·.2.1)
  let dependencies := schemas.filterMap (·.2.2)
  let native := ((vars.filter (!names.contains ·)) ++ dependencies).eraseDups
  let declarations := String.join (schemas.map fun (_,name,dep) =>
    s!" ({name}: {if name.startsWith "F" then "set" else "wff"}{match dep with | some y => s!" {y}" | none => ""})")
  let hypotheses := schemaProofPremises ctx schemas proof
  let name := s!"{ctx.auxBase}_nrc{(← ctx.aux.get).size}"
  let bound := if native.isEmpty then "" else s!" \{{" ".intercalate native}: nat}"
  ctx.aux.modify (·.push s!"theorem {name}{bound}{declarations}{String.join (hypotheses.map (·.1))}:\n  $ {statement} $ =\n'{proof};")
  return s!"(!! {name} {" ".intercalate (native ++ hypotheses.map (·.2))})"

/-- Alpha-convert the step binders through checked pointwise step agreement. -/
partial def nrcAlign (n r : String) (F Z C : M) (m s : String) : PM (M × String) := do
  if n == m && r == s then return (.app "nrc" [.var n,.var r,F,Z,C],"eqsid")
  let B := (F.subst n (cv m)).subst r (cv s)
  let result := M.app "nrc" [.var m,.var s,B,Z,C]
  let k ← freshP "nrcArg"; let a ← freshP "nrcAcc"
  let left := M.app "sbs" [.var k,.var n,.app "sbs" [.var a,.var r,F]]
  let right := M.app "sbs" [.var k,.var m,.app "sbs" [.var a,.var s,B]]
  let equality ← eqv [] left right
  let step := s!"(!! ax_gen {k} (!! ax_gen {a} (trud {equality})))"
  let original := M.app "nrc" [.var n,.var r,F,Z,C]
  let statement := wceq original result
  let proof := s!"(!! nrc_step_equiv {n} {r} {m} {s} {k} {a} {step})"
  return (result,← saveNrcProof statement proof)

partial def nrcCommonBinders (n r m s : String) (Z C W D : M)
    (extra : List String) : PM (String × String) := do
  let avoid := (← read).G.vars ++ extra ++ Z.vars ++ C.vars ++ W.vars ++ D.vars
  if !avoid.contains m && !avoid.contains s then return (m,s)
  if !avoid.contains n && !avoid.contains r then return (n,r)
  return (← freshP "nrcIndex",← freshP "nrcPrev")

partial def sbscAlign (x : String) (A F : M) (y : String) : PM (M × String) := do
  if x == y then return (.app "sbsc" [.var x,A,F],"eqsid")
  let G := F.subst x (cv y)
  let w ← freshP "schemaValue"
  let left := M.app "sbs" [.var w,.var x,F]
  let right := M.app "sbs" [.var w,.var y,G]
  let equality ← eqv [] left right
  let statement := wceq (.app "sbsc" [.var x,A,F]) (.app "sbsc" [.var y,A,G])
  let step := s!"(!! ax_gen {w} (trud {equality}))"
  let proof := s!"(!! sbsc_family_equiv {x} {y} {w} {step})"
  return (.app "sbsc" [.var y,A,G],← saveNrcProof statement proof)

partial def sbscCompare (P Q : M) (extra : List String)
    (convert : M → M → PM String) : PM (Option String) := do
  let (.app "sbsc" [.var x,A,F],.app "sbsc" [.var y,B,G]) := (P,Q) | return none
  let avoid := (← read).G.vars ++ extra ++ A.vars ++ B.vars
  let z ← if !avoid.contains y then pure y else if !avoid.contains x then pure x else freshP "schemaArg"
  let (P',ep) ← sbscAlign x A F z
  let (Q',eq) ← sbscAlign y B G z
  let .app _ [_,_,F'] := P' | throwError "sbsc alpha conversion"
  let .app _ [_,_,G'] := Q' | throwError "sbsc alpha conversion"
  let middle := s!"(!! sbsceqd {z} {← convert A B} {← convert F' G'})"
  return some s!"(eqstr4d (eqstrd (a1i {ep}) {middle}) (a1i {eq}))"

partial def sbscApplication (P Q : M) : Option (String × M × String) :=
  match P,Q with
  | .app "sbs" [.var t,.var y,F],.app "sbsc" [.var z,A,.app "sbs" [.var z',.var y',G]] =>
    if z == z' && y == y' && F == G then
      some (t,A,s!"(! sbsc_apply_eq {z} {y} $ {A} $ $ {F} $ {t})")
    else none
  | _,_ => none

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

/-- Reduce a conditional only from checked evidence for its actual control.
This conversion is separate from substitution, so induction motives retain
their conditional structure while their index is being instantiated. -/
partial def conditionalClassStep (value : M) : PM (Option (M × String)) := do
  let .app "ifc" [condition,positive,negative] := value | return none
  let mut evidence : Option (Bool × String) := none
  -- eqv's closed conversions may be lifted under a different context. Only
  -- unconditional control proofs are valid here; local assumptions belong
  -- to the explicitly contextual finite/conditional proof conversions.
  if condition == wtru then evidence := some (true,"itru")
  else if let .app "eqs" [left,right] := condition then
    if left == right then evidence := some (true,s!"(! eqsid $ {left} $)")
    else if let .app "nsc" [predecessor] := left then
      if right == .app "nzc" [] then
        evidence := some (false,s!"(nsc_ne_nzc {← issetPf predecessor})")
    else if let .app "nsc" [predecessor] := right then
      if left == .app "nzc" [] then
        evidence := some (false,s!"(mpbi (noteqi eqscomb) (nsc_ne_nzc {← issetPf predecessor}))")
  let some (selected,proof) := evidence | return none
  return some (if selected then positive else negative,
    s!"(ax_mp {if selected then "ifpos" else "ifneg"} {proof})")

partial def eqv (s : List (String × M × String)) (P Q : M) : PM String := withIncRecDepth do
  if let .app "cv" [.var x] := P then
    if s.any (·.1 == x) then return ← eqvApp s P Q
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
    if let .app "nrc" [.var n,.var r,_,_,_] := P then
      return s!"(a1i (trud (!! nrceqd {n} {r} eqsidd eqsidd eqsidd)))"
    if (binders P).isEmpty then return if isClass P then "eqsidd" else "biidd"
    -- Prove the binder-explicit reflexivity closed, then weaken it. The
    -- surrounding context may already mention these bound names.
    if let some (_,pr) ← sbStep P then
      return if isClass P then s!"(a1i (eqstr {pr} (eqscom {pr})))"
        else s!"(a1i (bitr {pr} (bicom {pr})))"
    return s!"(a1i (trud {← eqvApp [] P Q}))"
  if let some proof ← sbscCompare P Q (s.flatMap fun (x,C,_) => x :: C.vars) (eqv s) then return proof
  -- Keep the motive structurally intact while a class substitution is being
  -- proved. Constant reduction is a separate closed conversion afterwards.
  if s.isEmpty then
    if let some (P',proof) ← conditionalClassStep P then
      return s!"\{(eqstrd (a1i {proof}) {← eqv s P' Q}) : $ {wi wtru (wceq P Q)} $}"
    if let some (Q',proof) ← conditionalClassStep Q then
      return s!"\{(eqstr4d {← eqv s P Q'} (a1i {proof})) : $ {wi wtru (wceq P Q)} $}"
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
  if (P matches .app "nrc" _) && (Q matches .app "nrc" _) then return ← eqvApp s P Q
  if let some (P',pr) ← recursionUnfold P then
    let result ← eqv s P' Q
    return if isClass P then s!"(eqstrd (a1i {pr}) {result})" else s!"(bitrd (a1i {pr}) {result})"
  if let some (Q',pr) ← recursionUnfold Q then
    let result ← eqv s P Q'
    return if isClass Q then s!"(eqstr4d {result} (a1i {pr}))" else s!"(bitr4d {result} (a1i {pr}))"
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
  if let .var F := P then
    if let some (_,some y) := (← read).schemas.findSome? (fun (_,name,dep) =>
        if name == F then some (name,dep) else none) then
      if let some (_,A,p) := s.find? (·.1 == y) then
        match Q,A with
        | .app "sbs" [.var t,.var y',.var F'],.app "cv" [.var t'] =>
          if y == y' && F == F' && t == t' then
            let equality := if p == "cveq" then "id" else s!"(syl cvinj {p})"
            return s!"(syl (!! sbsq {y}) {equality})"
        | .app "sbsc" [.var z,A',.app "sbs" [.var z',.var y',.var F']],_ =>
          if z == z' && y == y' && F == F' && A == A' then
            return s!"(eqstrd (a1i (eqscom (!! sbsid {y}))) (syl (!! sbsc_apply_eq {z} {y}) {p}))"
        | _,_ => pure ()
  if let some (x,A,rule) := sbscApplication P Q then
    if let some (_,C,proof) := s.find? (·.1 == x) then
      if C == A then return s!"(syl {rule} {proof})"
  if let (.app "nrc" [.var n,.var r,F,Z,C],.app "nrc" [.var m,.var t,B,W,D]) := (P,Q) then
    let extra := s.flatMap fun (x,C,_) => x :: C.vars
    let (u,v) ← nrcCommonBinders n r m t Z C W D extra
    let (P',ep) ← nrcAlign n r F Z C u v
    let (Q',eq) ← nrcAlign m t B W D u v
    let .app _ [_,_,F',_,_] := P' | throwError "nrc alpha conversion"
    let .app _ [_,_,B',_,_] := Q' | throwError "nrc alpha conversion"
    let middle := s!"(!! nrceqd {u} {v} {← eqv s F' B'} {← eqv s Z W} {← eqv s C D})"
    return s!"(eqstr4d (eqstrd (a1i {ep}) {middle}) (a1i {eq}))"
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
      -- Use the bridge's deduction-form native universe congruence.
      -- under `eale`, `cveq` means the hypothesis is already `x = y` (`id`), as for `sbeq1`
      let eq := if p == "cveq" then "id" else s!"(syl cvinj {p})"
      return s!"(wtgueqd {eq})"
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
      let mut pairs : List (M × M × Bool) := []
      let mut i := 0
      for p in as.zip bs do
        let drop := match d? with
          | some d => d.params[i]?.map (·.2) == some "bnd"
          | none => if recursionBound f i then true else match p.1 with
            | .var v => (f.startsWith "dc_" || f.startsWith "dw_") && isBoundArg v
            | _ => false
        if !drop then pairs := pairs ++ [(p.1,p.2,recursionNative f i)]
        i := i + 1
      let native := ["wel","eq","wkp","wsng","wupr","sss","weqnt","wtgu"].contains f
      let ps ← pairs.mapM fun (a,b,isNative) =>
        if (native || isNative) && a == b then pure "eqidd" else eqv s a b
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
  if let some proof ← sbscCompare P Q control.vars (eqvProp control positive guard) then return proof
  if let (.app "nrc" [.var n,.var r,F,Z,C],.app "nrc" [.var m,.var t,B,W,D]) := (P,Q) then
    let (u,v) ← nrcCommonBinders n r m t Z C W D control.vars
    let (P',ep) ← nrcAlign n r F Z C u v
    let (Q',eq) ← nrcAlign m t B W D u v
    let .app _ [_,_,F',_,_] := P' | throwError "nrc alpha conversion"
    let .app _ [_,_,B',_,_] := Q' | throwError "nrc alpha conversion"
    let middle := s!"(!! nrceqd {u} {v} {← eqvProp control positive guard F' B'} {← eqvProp control positive guard Z W} {← eqvProp control positive guard C D})"
    return s!"(eqstr4d (eqstrd (a1i {ep}) {middle}) (a1i {eq}))"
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
  if let some (P',pr) ← recursionUnfold P then
    let result ← eqvProp control positive guard P' Q
    return if isClass P then s!"(eqstrd (a1i {pr}) {result})" else s!"(bitrd (a1i {pr}) {result})"
  if let some (Q',pr) ← recursionUnfold Q then
    let result ← eqvProp control positive guard P Q'
    return if isClass Q then s!"(eqstr4d {result} (a1i {pr}))" else s!"(bitr4d {result} (a1i {pr}))"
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
        | none => recursionBound f i
      match bound with
      | true =>
        unless a == b do throwError "propositional congruence needs a bound-argument conversion: {P} vs {Q}"
      | false =>
        let native := ["wel","eq","wkp","wsng","wupr","sss","weqnt","wtgu","cv"].contains f
        ps := ps ++ [← if (native || recursionNative f i) && a == b then pure "eqidd" else eqvProp control positive guard a b]
    return s!"({← boundNames f as lemma} {" ".intercalate ps})"
  | _,_ => throwError "propositional congruence: {P} vs {Q}"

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
  | .app "sbsc" [.var y,A,F] =>
    let witness ← freshP "schemaSet"
    let total := s!"(!! ax_gen {y} {← issetPf F})"
    return s!"(!! sbsc_set {y} {witness} {← issetPf A} {total})"
  | .app "nrc" [.var n,.var r,_,_,_] => return s!"(!! nrc_set {n} {r})"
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

/-- A total step is justified by the ordinary, closed sethood generator. -/
def nrcStepSethood (n r : String) (F : M) : PM String := do
  let statement := wal n (wal r (.app "isset" [F]))
  saveNrcProof statement s!"(!! ax_gen {n} (!! ax_gen {r} {← issetPf F}))"

mutual
/-- Membership evidence from recorded guards, zero/successor closure, and
checked conditional branches. Lowered definitions are unfolded literally. -/
partial def natPf (C : M) : PM Pf := do
  let c ← read
  let guard := naturalGuard C
  if let some i := c.hyps.findIdx? (·.2 == guard) then
    return ⟨guard,proj (c.hyps.size - 1 - i)⟩
  match C with
  | .app "sbs" _ | .app "sbsc" _ =>
    let typed ← schemaResultPf C
    let conversion ← eqv [] typed.stmt guard
    return ⟨guard,s!"(mpbid {conversion} {typed.pf})"⟩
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
  | .app "nrc" [.var n,.var r,F,Z,index] =>
    if index == .app "nzc" [] then
      let base ← natPf Z
      let zero := s!"(! nrc_zero {n} {r} $ {F} $ $ {Z} $ {← issetPf Z})"
      return ⟨guard,s!"(mpbird (wceleq1d (a1i {zero})) {base.pf})"⟩
    unless ← natPreludeAvailable.get do
      throwError "data recursion natural-result typing requires emitted recursion-nat.mm1"
    let ni ← freshP "natIndex"; let ri ← freshP "natPrev"
    let (aligned,alpha) ← nrcAlign n r F Z index ni ri
    let .app _ [_,_,body,_,_] := aligned | throwError "natural-result alpha conversion"
    let base ← natPf Z
    let argument ← natPf index
    let indexId ← mkFreshFVarId
    let previousId ← mkFreshFVarId
    let step ← withReader (fun ctx => { ctx with hyps := (ctx.hyps.push (indexId,naturalGuard (cv ni))).push (previousId,naturalGuard (cv ri)) }) (natPf body)
    let preservationStatement := wal ni (wal ri (wi (naturalGuard (cv ni))
      (wi (naturalGuard (cv ri)) (naturalGuard body))))
    let preservation ← saveNrcProof (wi c.G preservationStatement)
      s!"(!! iald {ni} (!! iald {ri} (exp (exp {step.pf}))))"
    let total ← nrcStepSethood ni ri body
    let proof := s!"(!! nrc_natural_core {ni} {ri} {← issetPf Z} {total} {base.pf} {preservation} {← issetPf index} {argument.pf})"
    let typed ← saveNrcProof (wi c.G (naturalGuard aligned)) proof
    return ⟨guard,s!"(mpbird (wceleq1d (a1i {alpha})) {typed})"⟩
  | _ =>
    if let some B ← unfoldDef C then
      let h ← natPf B
      return ⟨guard,h.pf⟩
    throwError "natural membership has no recorded guard or zero/successor/conditional proof: {C}"

/-- Discharge an actual domain obligation, never just the function's range. -/
partial def representedGuardPf (guard : M) : PM Pf := do
  let ctx ← read
  if let some i := ctx.hyps.findIdx? (·.2 == guard) then
    return ⟨guard,proj (ctx.hyps.size - 1 - i)⟩
  let .app "wcel" [C,U] := guard | throwError "unsupported represented typing guard: {guard}"
  if U == .app "nomc" [] then return ← natPf C
  unless guard == (← propGuard C) do throwError "unsupported represented typing guard: {guard}"
  if C matches .app "sbs" _ | .app "sbsc" _ then
    let typed ← schemaResultPf C
    return ⟨guard,s!"(mpbid {← eqv [] typed.stmt guard} {typed.pf})"⟩
  if let some formula ← propValueFormula C then
    let some definition := (← defRegistry.get).byLean[`ConLeche.SetTheory.truthVal]? |
      throwError "source truthVal definition unavailable"
    let sourceGuard ← propGuard (.app definition.name [formula])
    return ⟨guard,s!"(mpbid {← eqv [] sourceGuard guard} (a1i (! cl_truthVal_mem_univZero $ {formula} $)))"⟩
  throwError "represented value has no recorded typing guard: {guard}"

/-- Instantiate a schema's declared source-type contract at the actual class
argument, including compound arguments represented by sbsc. -/
partial def schemaResultPf (C : M) : PM Pf := do
  let (F,y,A) ← match C with
    | .app "sbs" [.var t,.var y,.var F] => pure (F,y,cv t)
    | .app "sbsc" [.var z,A,.app "sbs" [.var z',.var y,.var F]] =>
      unless z == z' do throwError "unsupported schema application shape: {C}"
      pure (F,y,A)
    | _ => throwError "unsupported schema application shape: {C}"
  let some contract := (← read).schemaContracts.lookup F |
    throwError "schema application has no recorded source typing contract: {C}"
  let ctx ← read
  let some premise := ctx.hyps.findIdx? (·.2 == contract) |
    throwError "schema application has no typing-contract evidence: {C}"
  let contractProof := proj (ctx.hyps.size - 1 - premise)
  let .app "al" [.var binder,body] := contract | throwError "schema typing contract is not universal"
  unless binder == y do throwError "schema typing contract binder mismatch"
  -- The argument may itself mention F. Substitute its domain separately from
  -- the range template, so nested calls do not rewrite F inside the argument.
  let instantiateBody := fun argument result => match body with
    | .app "im" [domain,range] => wi (domain.subst y argument) (range.substVar F result)
    | _ => body.substVar F result
  let instantiated := instantiateBody A C
  let nonfreeVariableResult ← do
    let z ← freshP "typingNonfree"
    let range := s!"(!! nf_wcel {y} {z} (!! nfsbs1 {y}) nfsv)"
    pure (match body with | .app "im" _ => s!"(nfim nfv {range})" | _ => range)
  let proof ← match A with
    | .app "cv" [.var _] =>
      let conversion ← eqv [(y,A,"cveq")] body instantiated
      pure s!"(syl (!! ealeh {y} {nonfreeVariableResult} {conversion}) {contractProof})"
    | _ => do
      let w ← freshP "typedArgument"
      let variableValue := M.app "sbs" [.var w,.var y,.var F]
      let atW := instantiateBody (cv w) variableValue
      let variableConversion ← eqv [(y,cv w,"cveq")] body atW
      let valueConversion ← eqv [(w,A,"id")] atW instantiated
      let branch := s!"(mpbid (anwr {valueConversion}) (anwl (syl (!! ealeh {y} {nonfreeVariableResult} {variableConversion}) {contractProof})))"
      pure s!"(mpi {← issetPf A w} (!! eexda {w} {branch}))"
  if let .app "im" [domain,range] := instantiated then
    let argument ← representedGuardPf domain
    return ⟨range,s!"(mpd {argument.pf} {proof})"⟩
  return ⟨instantiated,proof⟩
end

/-- A theorem's binder, as lowered. -/
inductive BInfo where
  /-- a set: `A. x` in the statement -/
  | set (x : String)
  /-- a natural: `A. x (cv x ee. nomc -> ...)` -/
  | nat (x : String)
  /-- A represented source data value with its actual carrier guard. -/
  | data (x : String) (guard : M)
  /-- a hypothesis: `T ->` in the statement -/
  | hyp (T : M)
  /-- a schematic variable: `(p: wff y)`, `(F: set y)` or `(P: wff)` -/
  | schema (name : String) (isClass : Bool) (dep : Option String) (typing : Option M := none)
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
    if ← isNat t then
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
    else if let some carrier ← finiteCarrier? t then
      let nm ← freshP "value"
      let guard := wcel (cv nm) carrier
      withReader (fun c => {c with sets := (id,nm) :: c.sets,hyps := c.hyps.push (id,guard)}) do
        introBinders xs (acc.push (.data nm guard)) k
    else if t.isForall && !(← Meta.isProp t) then
      let .forallE _ _ cod _ := t | throwError "impossible"
      let isCls := !cod.isProp
      let p ← freshP (if isCls then "F" else "p")
      let y ← freshP "y"
      -- Logical predicate schemas remain formula templates. The class-valued
      -- schema interface carries the source value's range contract.
      let checkedContract : Except MessageData (Option M) ← try
          let typing ← schemaTypingContract x p y
          pure (.ok (if isCls then typing else none))
        catch ex => pure (.error ex.toMessageData)
      let contract := checkedContract.toOption.getD none
      withReader (fun c => { c with
          schemas := (id, p, some y) :: c.schemas,
          hyps := (match contract with
            | some obligation => c.hyps.push (id,obligation)
            | none => c.hyps),
          schemaContracts := (match contract with
            | some obligation => (p,obligation) :: c.schemaContracts
            | none => c.schemaContracts) }) do
        let result ← introBinders xs (acc.push (.schema p isCls (some y) contract)) k
        -- Let source-native uses report their more precise model boundary
        -- first, while still rejecting an unused unsupported schema type.
        if let .error message := checkedContract then throwError message
        pure result
    else if ← Meta.isProp t then
      let T ← lP t
      withReader (fun c => { c with hyps := c.hyps.push (id, T) }) do
        introBinders xs (acc.push (.hyp T)) k
    else
      let _ ← sourceTypeGuard t (cv "sourceBinder")
      throwError "unsupported source binder type: {t}"

/-- Wrap a statement (and its proof in context) with the binders, from the
inside out. -/
def wrapBinders (bs : Array BInfo) (stmt : M) (pf : String) : M × String :=
  bs.foldr (init := (stmt, pf)) fun b (s, p) => match b with
    | .set x => (wal x s, s!"(!! iald {x} {p})")
    | .nat x => (wal x (wi (naturalGuard (cv x)) s), s!"(!! iald {x} (exp {p}))")
    | .data x guard => (wal x (wi guard s),s!"(!! iald {x} (exp {p}))")
    | .hyp T => (wi T s, s!"(exp {p})")
    | .schema _ _ _ (some contract) => (wi contract s,s!"(exp {p})")
    | .schema .. => (s, p)

/-- Add explicit graph/model premises for source fields used by a declaration.
These are representations of the supplied instance, not extra target axioms
and not a substitution of an independently chosen universe chain. -/
def withModelAssumptions (name : Name) (k : Array BInfo → PM α) : PM α := do
  let c ← read
  let some inst := c.setTheory | throwError "source model instance unavailable"
  let fields ← sourceFields c.V inst
  let fields ← requiredModelFields name fields handPorted
  if fields.isEmpty then return ← k #[]
  let mut bindings := #[]
  for field in fields do
    let graph ← freshP "model"
    bindings := bindings.push (← bindModelField field c.V inst (cv graph))
  withReader (fun c => { c with modelFields := bindings }) do
    let mut binders : Array BInfo := #[]
    let mut hypotheses := #[]
    let mut laws := #[]
    let mut contracts := #[]
    for field in bindings do
      let .app "cv" [.var graph] := field.graph | throwError "model graph must be a represented set"
      let mut parts : Array M := #[.app "ngraph" [.var graph]]
      let mut sources := #[]
      for law in field.spec.laws do
        let proof ← mkAppOptM law #[some c.V, some inst]
        sources := sources.push proof
        parts := parts.push (← lP (← inferType proof))
      let contract := (parts.extract 1 parts.size).foldl wa parts[0]!
      let id ← mkFreshFVarId
      hypotheses := hypotheses.push (id, contract)
      contracts := contracts.push (field.spec.index, id, contract)
      binders := binders.push (.set graph) |>.push (.hyp contract)
      for i in [:sources.size] do
        laws := laws.push ({ source := sources[i]!, statement := parts[i + 1]!, hypothesis := id, component := i + 1, components := parts.size } : ModelLaw)
    withReader (fun c => { c with hyps := c.hyps ++ hypotheses, modelLaws := c.modelLaws ++ laws, modelContracts := c.modelContracts ++ contracts }) (k binders)

/-- The binder declarations of a theorem with statement `S`. -/
def declBinders (S : M) (bs : Array BInfo) : String :=
  let dependencies := bs.toList.filterMap fun binder => match binder with
    | .schema _ _ dependency _ => dependency
    | _ => none
  let bnd := (binders S ++ dependencies).eraseDups
  let b := if bnd.isEmpty then "" else s!" \{{" ".intercalate bnd}: nat}"
  let b := bs.foldl (init := b) fun acc bi => match bi with
    | .schema p cls dep _ =>
      if !cls && dep.isNone && !S.vars.contains p then acc else
        acc ++ s!" ({p}: {if cls then "set" else "wff"}{match dep with | some y => s!" {y}" | none => ""})"
    | _ => acc
  -- a function on `V` is set-valued: `(hF: $ A. y isset F $)`
  bs.foldl (init := b) fun acc bi => match bi with
    | .schema p true (some y) _ => acc ++ s!" (h{p}: $ (al {y} (isset {p})) $)"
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

/-- Compute a callee's actual conditional model header in a type-only scope.
The graph producers retain the caller's exact source V and instance. -/
def modelCitationStatement (name : Name) (type : Expr) :
    PM (M × Array BInfo × Array (Nat × Expr)) := do
  -- The same source field expression lowers to a different graph binder in
  -- this temporary callee scope, so caller expression-cache entries cannot
  -- be reused while constructing its model laws.
  let cache ← IO.mkRef {}
  withReader (fun ctx => {ctx with cache}) <| withModelAssumptions name fun model => do
    let (statement,binders) ← schemaStmt type
    let ctx ← read
    let sources := if model.isEmpty then #[] else
      ctx.modelFields.map fun field => (field.spec.index,field.sourceGraph)
    return ((wrapBinders model statement "").1,binders,sources)

mutual
/-- A contextual computation equality. Successor reduction consumes an
actual natural-index proof and two set witnesses; its step proof is total. -/
partial def nrcComputation (P : M) : PM (Option (M × String)) := do
  let .app "nrc" [.var n,.var r,F,Z,C] := P | return none
  if C == .app "nzc" [] then
    return some (Z,s!"(a1i (! nrc_zero {n} {r} $ {F} $ $ {Z} $ {← issetPf Z}))")
  let .app "nsc" [D] := C | do
    if F.vars.contains n || F.vars.contains r then return none
    unless ← natPreludeAvailable.get do return none
    let ctx ← read
    let nonzero := wn (wceq C (.app "nzc" []))
    let evidence ← if let some position := ctx.hyps.findIdx? (·.2 == nonzero) then
        pure (some (proj (ctx.hyps.size - 1 - position)))
      else if let some position := ctx.hyps.findIdx? (·.2 == wn (wceq (.app "nzc" []) C)) then
        pure (some s!"(mpbid (a1i (noteqi eqscomb)) {proj (ctx.hyps.size - 1 - position)})")
      else pure none
    let some evidence := evidence | return none
    let natural ← try natPf C catch _ => return none
    let proof := s!"(!! nrc_constant_nonzero_core {n} {r} {← issetPf Z} {← issetPf F} {← issetPf C} {natural.pf} {evidence})"
    return some (F,← saveNrcProof (wi ctx.G (wceq P F)) proof)
  unless ← natPreludeAvailable.get do
    throwError "data recursion computation requires emitted recursion-nat.mm1"
  let natural ← natPf D
  let hZ ← issetPf Z
  let hF ← nrcStepSethood n r F
  let N ← freshP "nrIndex"; let A ← freshP "nrValue"
  let previous := M.app "nrc" [.var n,.var r,F,Z,D]
  let hN := "(anwl anr)"
  let indexEq := s!"(syl (!! nrc_index_eq {n} {r}) {hN})"
  let naturalN := s!"(mpbird (wceleq1d {hN}) (anwl (anwl {natural.pf})))"
  let previousA := s!"(eqstr4d anr {indexEq})"
  let core := s!"(! nrc_successor_core {n} {r} $ {F} $ $ {Z} $ {N} {A} {hZ} {hF})"
  let successor := s!"(mpd {previousA} (mpd {naturalN} (a1i {core})))"
  let successorIndex := s!"(syl (!! nrc_index_eq {n} {r}) (nsceqd {hN}))"
  let step := M.app "sbs" [.var N,.var n,.app "sbs" [.var A,.var r,F]]
  let nativeValue := (F.subst r (cv A)).subst n (cv N)
  let result := (F.subst r previous).subst n D
  let eval ← eqv [] step nativeValue
  let substitution ← eqv [(N,D,hN),(A,previous,"anr")] nativeValue result
  let value := s!"(eqstrd (a1i (trud {eval})) {substitution})"
  let computed := s!"(eqstrd (eqstr3d {successorIndex} {successor}) {value})"
  let proof := s!"(mpi {← issetPf D} (!! eexda {N} (mpi {← issetPf previous} (!! eexda {A} {computed}))))"
  return some (result,← saveNrcProof (wi (← read).G (wceq P result)) proof)

/-- Normalize data-recursion redexes while retaining a proof under the actual
ambient context. Binder bodies are left for the closed alpha converter. -/
partial def normalizeNrc (P : M) : PM (M × String) := withIncRecDepth do
  let identity ← eqv [] P P
  if let .app "nrc" [.var n,.var r,F,Z,C] := P then
    let (Z',ez) ← normalizeNrc Z
    let (C',ec) ← normalizeNrc C
    let Q := M.app "nrc" [.var n,.var r,F,Z',C']
    let first := if P == Q then identity else
      s!"(sylc (! nrc_seed_index_eq {n} {r} $ {F} $ $ {Z} $ $ {Z'} $ $ {C} $ $ {C'} $) {ez} {ec})"
    if let some (R,computation) ← nrcComputation Q then
      let (R',last) ← normalizeNrc R
      return (R',s!"(eqstrd (eqstrd {first} {computation}) {last})")
    return (Q,first)
  if let some (Q,proof) ← sbStep P then
    let (R,last) ← normalizeNrc Q
    return (R,if isClass P then s!"(eqstrd (a1i {proof}) {last})" else s!"(bitrd (a1i {proof}) {last})")
  let .app f args := P | return (P,identity)
  if let .app "sbc" [.var binder,argument,body] := P then
    let (normalized,proof) ← normalizeNrc argument
    if argument == normalized then return (P,identity)
    return (.app "sbc" [.var binder,normalized,body],s!"(!! sbceqd {binder} {proof})")
  if ["al","ex","ab","sb","sbs","sbc"].contains f then return (P,identity)
  if let some body ← unfoldDef P then
    if body matches .app "nrc" _ then
      let (R,proof) ← normalizeNrc body
      return (R,s!"\{{proof} : $ {wi (← read).G (wceq P R)} $}")
  let definition := (← defRegistry.get).byName[f]?
  let mut children : List (M × String) := []
  for i in List.range args.length do
    let a := args[i]!
    let bound : Bool := match definition with
      | some d => d.params[i]?.map (·.2) == some "bnd"
      | none => recursionBound f i
    let native := recursionNative f i || ["cv","wel","eq","wkp","wsng","wupr","sss","weqnt","wtgu"].contains f
    if bound || native then children := children ++ [(a,"eqidd")]
    else children := children ++ [← normalizeNrc a]
  let Q := M.app f (children.map (·.1))
  if P == Q then return (P,identity)
  let some lemma ← eqdForM f | throwError "data recursion normalization has no congruence for {f}"
  let proofs := (List.range args.length).filterMap fun i =>
    let bound : Bool := match definition with
      | some d => d.params[i]?.map (·.2) == some "bnd"
      | none => recursionBound f i
    if bound then none else some children[i]!.2
  return (Q,s!"({← boundNames f args lemma} {" ".intercalate proofs})")
end

/-- Turn a proof of `G -> P` into one of `G -> Q`, for `Q` equal to `P` up to
renaming bound variables (or `~a` against `a -> F.`). -/
def coerce (p : Pf) (Q : M) : PM Pf := do
  if p.stmt == Q then return p
  if let .app "sbc" [.var x,C,B] := p.stmt then
    if B.subst x C == Q && !(← read).schemas.any (fun (_,name,_) => B.vars.contains name) then
      let conversion ← eqv [(x,C,"id")] B Q
      return ⟨Q,s!"(sylib (!! sbceval {x} {← issetPf C} {conversion}) {p.pf})"⟩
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
  try
    let e ← eqv [] p.stmt Q
    return { stmt := Q, pf := s!"(mpbid (a1i (trud {e})) {p.pf})" }
  catch original =>
    let (P',ep) ← normalizeNrc p.stmt
    let (Q',eq) ← normalizeNrc Q
    if P' == p.stmt && Q' == Q then throw original
    let middle ← eqv [] P' Q'
    let conversion := s!"(bitr4d (bitrd {ep} (a1i (trud {middle}))) {eq})"
    return ⟨Q,s!"(mpbid {conversion} {p.pf})"⟩

/-- Expose the logical head consumed by a proof eliminator, with a checked
conversion for substitutions and folded propositional definitions. -/
partial def exposePf (p : Pf) : PM Pf := do
  if let some (Q,e) ← sbStep p.stmt then
    return ← exposePf ⟨Q,s!"(sylib {e} {p.pf})"⟩
  if let some Q ← unfoldDef p.stmt then
    return ← exposePf (← coerce p Q)
  return p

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
/-- A source set lemma's mechanically lowered template, instantiated only in
the target ambient set sort. Source data expressions need not have host type V. -/
partial def setLemmaPf (name : Name) (arguments : List M) : PM Pf := do
  let ctx ← read
  let some sourceInstance := ctx.setTheory | throwError "source instance unavailable for set proof"
  let source ← mkAppOptM name #[some ctx.V,some sourceInstance]
  let (statement,_,models) ← modelCitationStatement name (← inferType source)
  unless models.isEmpty do throwError "pure set lemma unexpectedly requires model fields: {name}"
  let mut proof : Pf := ⟨statement,s!"(a1i (!! {mm0Name name} {" ".intercalate (binders statement).eraseDups}))"⟩
  for argument in arguments do
    let .app "al" [.var binder,body] := proof.stmt | throwError "set lemma argument shape: {name}"
    proof ← instClass proof binder body argument
  return proof

/-- Membership in the actual source fold, using only source set laws and the
fixed conditional-class law. -/
partial def finiteMembershipView (value carrier : M) : PM Pf := do
  let registry ← defRegistry.get
  if carrier == (← sourceValue `ConLeche.SetTheory.empty #[]) then
    let negative ← setLemmaPf `ConLeche.SetTheory.not_mem_empty [value]
    return ⟨wb (wcel value carrier) wfal,s!"(mpbird (a1i eqfal) {negative.pf})"⟩
  if let .app name [left,right] := carrier then
    if (registry.byLean[`ConLeche.SetTheory.binUnion]?).map (·.name) == some name then
      let union ← setLemmaPf `ConLeche.SetTheory.mem_binUnion [value,left,right]
      let l ← finiteMembershipView value left
      let r ← finiteMembershipView value right
      let .app "iff" [_,L] := l.stmt | throwError "left carrier view"
      let .app "iff" [_,R] := r.stmt | throwError "right carrier view"
      return ⟨wb (wcel value carrier) (wo L R),s!"(bitrd {union.pf} (oreqd {l.pf} {r.pf}))"⟩
  if let .app name [element] := carrier then
    if (registry.byLean[`ConLeche.SetTheory.sing]?).map (·.name) == some name then
      return ← setLemmaPf `ConLeche.SetTheory.mem_sing [value,element]
  if let .app "ifc" [condition,left,right] := carrier then
    let l ← finiteMembershipView value left
    let r ← finiteMembershipView value right
    let .app "iff" [_,L] := l.stmt | throwError "positive carrier view"
    let .app "iff" [_,R] := r.stmt | throwError "negative carrier view"
    return ⟨wb (wcel value carrier) (wo (wa condition L) (wa (wn condition) R)),
      s!"(bitrd (a1i ifc_member) (oreqd (aneqd biidd {l.pf}) (aneqd biidd {r.pf})))"⟩
  throwError "finite source carrier is not a fold of guarded singletons: {carrier}"

partial def finiteCaseFormulas (view : FiniteView) (value : M) : PM (Array M) := do
  view.spec.constructors.mapM fun constructor => do
    let mut guard := wtru
    for proposition in constructor.propositions.toList.reverse do
      guard := wa (← lP proposition) guard
    return wa guard (wceq value (← lC view.constructors[constructor.index]!.lowering))

partial def finiteCarrierCases (view : FiniteView) (value : M) (membership : Pf) : PM Pf := do
  let carrier ← lC view.carrier.lowering
  let clauses ← finiteCaseFormulas view value
  let cases := clauses.foldl wo wfal
  let viewProof ← finiteMembershipView value carrier
  let viewProof ← coerce viewProof (wb (wcel value carrier) cases)
  let membership ← coerce membership (wcel value carrier)
  return ⟨cases,s!"(mpbid {viewProof.pf} {membership.pf})"⟩

/-- Typing of finite constructors consumes each actual source proof field. -/
partial def finiteValueTypingPf (term : Expr) : PM Pf := do
  let type ← inferType term
  let some view ← finiteView? type | throwError "source type has no finite data view"
  let value ← lC term
  let carrier ← lC view.carrier.lowering
  let target := wcel value carrier
  let ctx ← read
  if let some position := ctx.hyps.findIdx? (·.2 == target) then
    return ⟨target,proj (ctx.hyps.size - 1 - position)⟩
  let .const name _ := term.getAppFn | throwError "finite value has no recorded carrier guard: {term}"
  let some (.ctorInfo constructor) := (← getEnv).find? name |
    throwError "finite value has no recorded carrier guard: {term}"
  let proofs := term.getAppArgs.extract constructor.numParams term.getAppArgs.size
  unless proofs.size == constructor.numFields do throwError "finite constructor is not saturated"
  let mut guard : Pf := ⟨wtru,"(a1i itru)"⟩
  for proof in proofs.toList.reverse do guard := gAnd (← lPf proof) guard
  let leaf := gAnd guard (⟨wceq value value,"eqsidd"⟩ : Pf)
  let clauses ← finiteCaseFormulas view value
  let mut formula := wfal
  let mut proof := ""
  for i in [:clauses.size] do
    formula := wo formula clauses[i]!
    if i == constructor.cidx then proof := s!"(syl orr {leaf.pf})"
    else if i > constructor.cidx then proof := s!"(syl orl {proof})"
  let raw ← finiteMembershipView value carrier
  let equivalence ← coerce raw (wb target formula)
  return ⟨target,s!"(mpbird {equivalence.pf} {proof})"⟩

/-- Instantiate the source's unary class-family set lemma, retaining its
ordinary total-sethood premise. The family is an expression template. -/
partial def functionSetLemmaPf (name : Name) (dependency : String) (family : M)
    (arguments : List M) : PM Pf := do
  let ctx ← read
  let some sourceInstance := ctx.setTheory | throwError "source instance unavailable for function proof"
  let source ← mkAppOptM name #[some ctx.V,some sourceInstance]
  let (original,binders,models) ← modelCitationStatement name (← inferType source)
  unless models.isEmpty do throwError "function set lemma unexpectedly requires model fields"
  let mut statement := original
  let mut template := original
  let mut hypotheses := []
  let mut found := false
  for binder in binders do
    if let .schema parameter true (some y) none := binder then
      if found then throwError "function set lemma has more than one class family"
      found := true
      -- Instantiate the source template's bound family variable directly at
      -- the caller's binder, avoiding expansion of lamV's regime definition
      -- merely to reconcile two alpha-equivalent family names.
      template := template.rename y dependency
      statement := template.substVar parameter family
      hypotheses := [s!"(!! ax_gen {dependency} {← issetPf family})"]
  unless found do throwError "function set lemma has no class-family parameter"
  let parameters := (Compiler.binders template).eraseDups ++ hypotheses
  let mut proof : Pf := ⟨statement,s!"(a1i (!! {mm0Name name} {" ".intercalate parameters}))"⟩
  for argument in arguments do
    let .app "al" [.var binder,body] := proof.stmt | throwError "function set lemma argument shape"
    proof ← instClass proof binder body argument
  return proof

partial def naturalLiteralNePf (i j : Nat) : PM Pf := do
  if i == j then throwError "distinct numeral proof requested for equal indices"
  let numeral := fun n => (List.range n).foldl (fun value _ => M.app "nsc" [value]) (.app "nzc" [])
  let A := numeral i; let B := numeral j
  if j < i then
    let reversed ← naturalLiteralNePf j i
    return ⟨wn (wceq A B),s!"(mpbid (a1i (noteqi eqscomb)) {reversed.pf})"⟩
  let mut membership := s!"(mpbir (nsc_mem {← issetPf A}) (orr (! eqsid $ {A} $)))"
  for _ in [:j - i - 1] do
    membership := s!"(ax_mp (nr_mem_succ {← issetPf A}) {membership})"
  let noSelf ← setLemmaPf `ConLeche.SetTheory.not_mem_self [B]
  let memberSelf := s!"(mpbid (wceleq1d anr) (anwl (a1i {membership})))"
  return ⟨wn (wceq A B),s!"(sylib imfal (exp (sylc absurd (anwl {noSelf.pf}) {memberSelf})))"⟩

/-- Disjointness comes from the source injection law and its actual ordinal
tags. No datatype or constructor names determine a tag convention. -/
partial def finiteConstructorNePf (view : FiniteView) (i j : Nat) : PM Pf := do
  unless i < view.constructors.size && j < view.constructors.size && i != j do
    throwError "invalid finite constructor disjointness request"
  let ctx ← read
  let some sourceInstance := ctx.setTheory | throwError "source instance unavailable for constructor proof"
  let left ← lC view.constructors[i]!.lowering
  let right ← lC view.constructors[j]!.lowering
  let leftPayload ← mkAppOptM `Semantic.Source.proofPayload
    #[some ctx.V,some sourceInstance,some (mkNatLit view.spec.constructors[i]!.propositions.size)]
  let rightPayload ← mkAppOptM `Semantic.Source.proofPayload
    #[some ctx.V,some sourceInstance,some (mkNatLit view.spec.constructors[j]!.propositions.size)]
  let source ← mkAppOptM `ConLeche.SetTheory.Tower.inj_inj
    #[some ctx.V,some sourceInstance,some (mkNatLit i),some (mkNatLit j),some leftPayload,some rightPayload]
  let implication ← lPf source
  let equality := wceq left right
  let id ← mkFreshFVarId
  let impossible ← withReader (fun c => {c with hyps := c.hyps.push (id,equality)}) do
    let pair ← gMp (gLift implication) (gAssume equality)
    let tag ← gLeft pair
    let distinct ← naturalLiteralNePf i j
    return s!"(sylc absurd {distinct.pf} {tag.pf})"
  let statement := wn equality
  let proof ← saveNrcProof (wi ctx.G statement) s!"(sylib imfal (exp {impossible}))"
  return ⟨statement,proof⟩

partial def finiteDeepBeta? (value : M) : PM (Option (M × String)) := do
  let registry ← defRegistry.get
  let .app app [.app abstraction [.var binder,carrier,body],argument] := value | return none
  unless (registry.byLean[`ConLeche.SetTheory.app]?).map (·.name) == some app &&
      (registry.byLean[`ConLeche.SetModel.lamV]?).map (·.name) == some abstraction do return none
  let guard := wcel argument carrier
  let ctx ← read
  let membership ← if let some position := ctx.hyps.findIdx? (·.2 == guard) then
      pure (some (⟨guard,proj (ctx.hyps.size - 1 - position)⟩ : Pf))
    else do
      let mut found := none
      for view in ctx.finiteProofViews do
        unless carrier == (← lC view.carrier.lowering) do continue
        for constructor in view.spec.constructors do
          -- A nullary source constructor supplies its own membership proof.
          -- Proof-field constructors still require their recorded premises.
          unless constructor.propositions.isEmpty do continue
          unless argument == (← lC view.constructors[constructor.index]!.lowering) do continue
          let source := mkAppN (mkConst constructor.name view.spec.levels) view.spec.parameters
          found := some (← coerce (← finiteValueTypingPf source) guard)
      pure found
  let some membership := membership | return none
  let implication ← functionSetLemmaPf `ConLeche.SetModel.app_lamV binder body [carrier,argument]
  let evaluated ← gMp implication membership
  let result := body.subst binder argument
  let evaluated ← coerce evaluated (wceq value result)
  let proof ← saveNrcProof (wi ctx.G evaluated.stmt) evaluated.pf
  return some (result,proof)

/-- Checked beta and constructor-selector computation on the actual deep
source function value. Only recorded domain membership permits beta. -/
partial def normalizeFiniteExpr (view : FiniteView) (expression : M) : PM (M × String) := do
  let identity := if isClass expression then "eqsidd" else "biidd"
  if let some (result,proof) ← finiteDeepBeta? expression then
    let (normalized,last) ← normalizeFiniteExpr view result
    return (normalized,s!"(eqstrd {proof} {last})")
  if let .app "ifc" [condition,positive,negative] := expression then
    let mut evidence : Option (Bool × Pf) := none
    let ctx ← read
    if let some position := ctx.hyps.findIdx? (·.2 == condition) then
      evidence := some (true,⟨condition,proj (ctx.hyps.size - 1 - position)⟩)
    else if let some position := ctx.hyps.findIdx? (·.2 == wn condition) then
      evidence := some (false,⟨wn condition,proj (ctx.hyps.size - 1 - position)⟩)
    else if let .app "eqs" [left,right] := condition then
      if left == right then evidence := some (true,⟨condition,"eqsidd"⟩)
      else
        let values ← view.constructors.mapM (fun constructor => lC constructor.lowering)
        if let (some i,some j) := (values.findIdx? (· == left),values.findIdx? (· == right)) then
          evidence := some (false,← finiteConstructorNePf view i j)
    if let some (selected,witness) := evidence then
      let result := if selected then positive else negative
      let (normalized,last) ← normalizeFiniteExpr view result
      let equality := s!"(mpd {witness.pf} (a1i {if selected then "ifpos" else "ifneg"}))"
      return (normalized,s!"(eqstrd {equality} {last})")
  let .app function arguments := expression | return (expression,identity)
  if ["al","ex","ab","sb","sbs"].contains function then return (expression,identity)
  if let .app "sbc" [.var binder,argument,body] := expression then
    let (normalized,proof) ← normalizeFiniteExpr view argument
    if normalized == argument then return (expression,identity)
    return (.app "sbc" [.var binder,normalized,body],s!"(!! sbceqd {binder} {proof})")
  let definition := (← defRegistry.get).byName[function]?
  let mut children := []
  for i in [:arguments.length] do
    let argument := arguments[i]!
    let bound := match definition with
      | some d => d.params[i]?.map (·.2) == some "bnd"
      | none => recursionBound function i
    let native := recursionNative function i || ["cv","wel","eq","wkp","wsng","wupr","sss","wtgu","weqnt"].contains function
    children := children ++ [← if bound || native then pure (argument,"eqidd") else normalizeFiniteExpr view argument]
  let normalized := M.app function (children.map (·.1))
  if normalized == expression then return (expression,identity)
  let some lemma ← eqdForM function | throwError "finite computation lacks congruence for {function}"
  let proofs := (List.range arguments.length).filterMap fun i =>
    let bound : Bool := match definition with
      | some d => d.params[i]?.map (·.2) == some "bnd"
      | none => recursionBound function i
    if bound then none else some children[i]!.2
  let proof := s!"({← boundNames function arguments lemma} {" ".intercalate proofs})"
  if let some (result,beta) ← finiteDeepBeta? normalized then
    let (result,last) ← normalizeFiniteExpr view result
    return (result,s!"(eqstrd (eqstrd {proof} {beta}) {last})")
  return (normalized,proof)

partial def coerceFinite (view : FiniteView) (proof : Pf) (target : M) : PM Pf := do
  try coerce proof target catch _ =>
    let (sourceNrc,sourceNrcProof) ← normalizeNrc proof.stmt
    let (source,sourceFiniteProof) ← normalizeFiniteExpr view sourceNrc
    let (targetNrc,targetNrcProof) ← normalizeNrc target
    let (normalized,targetFiniteProof) ← normalizeFiniteExpr view targetNrc
    let ctx ← read
    let forward ← saveNrcProof (wi ctx.G (wb proof.stmt source))
      s!"(bitrd {sourceNrcProof} {sourceFiniteProof})"
    let backward ← saveNrcProof (wi ctx.G (wb target normalized))
      s!"(bitrd {targetNrcProof} {targetFiniteProof})"
    let actual ← coerce ⟨source,s!"(mpbid {forward} {proof.pf})"⟩ normalized
    return ⟨target,s!"(mpbird {backward} {actual.pf})"⟩

/-- Discover finite proof views from actual source subterm types. Binder bodies
are left to their own local proof contexts, so no temporary locals escape. -/
partial def sourceFiniteProofViews (expression : Expr) (views : List FiniteView := []) : PM (List FiniteView) := do
  let expression := headBetaNF expression
  let mut views := views
  let type ← inferType expression
  if let some spec ← finiteData? type then
    unless views.any (·.spec.type == spec.type) do
      if let some view ← finiteView? type then views := view :: views
  if let .mdata _ body := expression then return ← sourceFiniteProofViews body views
  if let .letE _ _ value body _ := expression then
    return ← sourceFiniteProofViews (body.instantiate1 value) views
  if let .proj _ _ subject := expression.getAppFn then
    views ← sourceFiniteProofViews subject views
  for argument in expression.getAppArgs do
    views ← sourceFiniteProofViews argument views
  return views

partial def coerceProof (proof : Pf) (target : M) : PM Pf := do
  try coerce proof target catch original =>
    let mut last := original
    for view in (← read).finiteProofViews do
      try return ← coerceFinite view proof target
      catch error => last := error
    throw last

partial def withDerivedPremise (id : FVarId) (statement : M) (evidence : Pf)
    (action : PM Pf) : PM Pf := do
  let ctx ← read
  let actual ← coerce evidence statement
  let actualProof ← saveNrcProof (wi ctx.G statement) actual.pf
  let result ← withReader (fun ctx => {ctx with hyps := ctx.hyps.push (id,statement)}) action
  let resultProof ← saveNrcProof (wi (wa ctx.G statement) result.stmt) result.pf
  return ⟨result.stmt,s!"(mpd {actualProof} (exp {resultProof}))"⟩

partial def finiteRecursorProof? (expression : Expr) (typing : Bool := false) : PM (Option Pf) := do
  let .const name _ := expression.getAppFn | return none
  let some (.recInfo recursor) := (← getEnv).find? name | return none
  let arguments := expression.getAppArgs
  let index := recursor.getMajorIdx
  if arguments.size <= index || recursor.numIndices != 0 || recursor.numMotives != 1 then return none
  let major := arguments[index]!
  let some view ← finiteView? (← inferType major) | return none
  unless recursor.numMinors == view.spec.constructors.size && recursor.all == [view.spec.name] do return none
  let saturated := mkAppN expression.getAppFn (arguments.extract 0 (index + 1))
  let resultType ← inferType saturated
  if typing then
    unless (← finiteData? resultType).isSome && arguments.size == index + 1 do return none
  else unless ← Meta.isProp resultType do return none
  let target ← if typing then
      let some guard ← sourceTypeGuard resultType (← lC saturated) | throwError "missing finite result guard"
      pure guard
    else lowerProofType resultType
  let value ← lC major
  let membership ← try sourceGuardPf major catch error => throwError "finite major guard: {error.toMessageData}"
  let cases ← try finiteCarrierCases view value membership catch error => throwError "finite case disjunction: {error.toMessageData}"
  if view.spec.constructors.isEmpty then
    let result : Pf := ⟨target,s!"\{(syl efal {cases.pf}) : $ {wi (← read).G target} $}"⟩
    return some (← if typing then pure result else applyArgs result (arguments.extract (index + 1) arguments.size).toList)
  let motive := arguments[recursor.numParams]!
  let (symbol,template) ← withLocalDeclD `finiteSubject (← inferType major) fun subject => do
    let symbol ← freshP "finiteSubject"
    let template ← withReader (fun ctx => {ctx with sets := (subject.fvarId!,symbol) :: ctx.sets}) do
      if typing then
        let variant := mkAppN saturated.getAppFn (saturated.getAppArgs.set! index subject)
        let some guard ← sourceTypeGuard (← inferType variant) (← lC variant) |
          throwError "missing finite branch result guard"
        pure guard
      else lowerProofType (mkApp motive subject)
    return (symbol,template)
  let original := template.subst symbol value
  let clauses ← finiteCaseFormulas view value
  let mut branches := #[]
  for constructor in view.spec.constructors do
    let clause := clauses[constructor.index]!
    let clauseId ← mkFreshFVarId
    let branch ← withReader (fun ctx => {ctx with hyps := ctx.hyps.push (clauseId,clause)}) do
      let sourceConstructor := mkAppN (mkConst constructor.name view.spec.levels) view.spec.parameters
      forallTelescopeReducing (← inferType sourceConstructor) fun proofs _ => do
        let sourceValue := mkAppN sourceConstructor proofs
        let variant := mkAppN saturated.getAppFn (saturated.getAppArgs.set! index sourceValue)
        let some iota ← sourceIotaView? variant | throwError "finite proof branch has no checked source iota view"
        let rec install (j : Nat) : PM Pf := do
          if h : j < proofs.size then
            let ctx ← read
            let some position := ctx.hyps.findIdx? (·.1 == clauseId) | throwError "finite case hypothesis unavailable"
            let mut guard ← gLeft ⟨clause,proj (ctx.hyps.size - 1 - position)⟩
            for _ in [:j] do guard ← gRight guard
            let evidence ← gLeft guard
            let proposition ← lP (← inferType proofs[j])
            withDerivedPremise proofs[j].fvarId! proposition evidence (install (j + 1))
          else
            let branchValue ← lC view.constructors[constructor.index]!.lowering
            let branchTarget := template.subst symbol branchValue
            let typed ← try finiteValueTypingPf sourceValue catch error => throwError "finite constructor membership: {error.toMessageData}"
            let typedId ← mkFreshFVarId
            withDerivedPremise typedId typed.stmt typed <| withReader (fun ctx =>
                {ctx with finiteProofViews := view :: ctx.finiteProofViews}) do
              let proof ← try coerceFinite view (← if typing then sourceGuardPf iota.value else lPf iota.value) branchTarget
                catch error => throwError "finite branch conversion: {error.toMessageData}"
              let ctx ← read
              let some position := ctx.hyps.findIdx? (·.1 == clauseId) | throwError "finite case equality unavailable"
              let equality ← gRight ⟨clause,proj (ctx.hyps.size - 1 - position)⟩
              let conversion ← eqvCong value branchValue equality.pf original branchTarget
              return ⟨original,s!"(mpbird {conversion} {proof.pf})"⟩
        try install 0 catch error => throwError "finite branch {constructor.name}: {error.toMessageData}"
    let saved ← saveNrcProof (wi (wa (← read).G clause) branch.stmt) branch.pf
    branches := branches.push (gImp clause {branch with pf := saved})
  let mut eliminate := "(a1i efal)"
  for branch in branches do eliminate := s!"(eord {eliminate} {branch.pf})"
  let result ← coerce ⟨original,s!"(mpd {cases.pf} {eliminate})"⟩ target
  return some (← if typing then pure result else applyArgs result (arguments.extract (index + 1) arguments.size).toList)

/-- Kernel singleton reduction can expose a proof-field projection. Recover
its premise from the sole constructor's actual guarded carrier. -/
partial def finiteProjectionProof? (expression : Expr) : PM (Option Pf) := do
  let .proj parent index subject := expression | return none
  let some view ← finiteView? (← inferType subject) | return none
  unless view.spec.name == parent && view.spec.constructors.size == 1 do return none
  unless index < view.spec.constructors[0]!.propositions.size do return none
  let value ← lC subject
  let membership ← sourceGuardPf subject
  let cases ← finiteCarrierCases view value membership
  let clauses ← finiteCaseFormulas view value
  let clause ← coerce cases clauses[0]!
  let mut fields ← gLeft clause
  for _ in [:index] do fields ← gRight fields
  return some (← coerce (← gLeft fields) (← lowerProofType (← inferType expression)))

/-- Read a source proof field from the corresponding left-nested model
contract, and apply only the remaining source arguments. -/
partial def modelLawProof? (expression : Expr) : PM (Option Pf) := do
  let ctx ← read
  for law in ctx.modelLaws do
    let mut sourceHead := expression.getAppFn
    let mut rest := expression.getAppArgs
    match sourceHead,law.source.getAppFn with
    | .const name _,.const expected _ =>
      unless name == expected do continue
      checkSourceApplication expression.getAppFn expression.getAppArgs
      let count := law.source.getAppArgs.size
      if rest.size < count then continue
      sourceHead := mkAppN sourceHead (rest.extract 0 count)
      rest := rest.extract count rest.size
    | .proj `ConLeche.SetTheory index sourceInstance,.const expected _ =>
      let some info := (← getEnv).getProjectionFnInfo? expected | continue
      unless index == info.i do continue
      let some expectedInstance := ctx.setTheory | throwError "source model instance unavailable"
      unless ← isDefEq sourceInstance expectedInstance do
        throwError "unsupported source SetTheory instance in proof projection"
    | _,_ => continue
    unless ← isDefEq sourceHead law.source do continue
    let some position := ctx.hyps.findIdx? (·.1 == law.hypothesis) |
      throwError "source model law has no recorded contract hypothesis: {sourceHead}"
    let mut proof : Pf := ⟨ctx.hyps[position]!.2,proj (ctx.hyps.size - 1 - position)⟩
    let mut components := law.components
    while components > law.component + 1 do
      proof ← gLeft proof
      components := components - 1
    if law.component > 0 then proof ← gRight proof
    proof ← coerce proof law.statement
    return some (← applyArgs proof rest.toList)
  -- Consume the very source application certificate stored by bindModelField.
  -- Its two sides must lower to a checked target equality for this same graph.
  for field in ctx.modelFields do
    let certificate := field.applicationLaw
    unless expression.getAppFn.constName? == certificate.getAppFn.constName? do continue
    let arguments := expression.getAppArgs
    let count := certificate.getAppArgs.size
    if arguments.size <= count then continue
    let some sourceInstance := ctx.setTheory | throwError "source model instance unavailable"
    unless (← isDefEq arguments[0]! ctx.V) && (← isDefEq arguments[1]! sourceInstance) do
      throwError "unsupported source SetTheory instance in model application certificate"
    unless ← isDefEq (mkAppN expression.getAppFn (arguments.extract 0 count)) certificate do continue
    checkWithKernel expression
    let target ← lP (← inferType expression)
    let .app "eqs" [left,right] := target |
      throwError "source model application certificate did not produce a value equality"
    return some ⟨target,← eqv [] left right⟩
  return none

/-- Instantiate the callee's graph inputs with the same source producers and
discharge its model conditions from the caller's checked hypotheses. -/
partial def applyModelHeader (proof : Pf) (models : Array (Nat × Expr)) : PM Pf := do
  let ctx ← read
  let mut result := proof
  for (index,sourceGraph) in models do
    let some field := ctx.modelFields.find? (·.spec.index == index) |
      throwError "citation requires a missing source model field {index}"
    unless ← isDefEq sourceGraph field.sourceGraph do
      throwError "citation source model graph does not match the supplied instance"
    result ← applyArgs result [sourceGraph]
    let .app "im" [required,body] := result.stmt |
      throwError "citation lost its model-contract premise"
    let some (_,hypothesis,contract) := ctx.modelContracts.find? (·.1 == index) |
      throwError "citation requires a missing source model contract {index}"
    let some position := ctx.hyps.findIdx? (·.1 == hypothesis) |
      throwError "citation model contract has no recorded hypothesis"
    let evidence ← coerce ⟨contract,proj (ctx.hyps.size - 1 - position)⟩ required
    result := ⟨body,s!"(mpd {evidence.pf} {result.pf})"⟩
  return result

/-- Build a concrete family's pointwise contract under the caller's actual
typing assumptions. The result is a deduction, so captured Nat parameters do
not have to be natural unconditionally. -/
partial def schemaArgumentTypingPf (argument : Expr) (F y : String) (contract : M) : PM Pf := do
  let _ ← schemaTypingContract argument F y
  let .forallE name domain _ bi := (← inferType argument) |
    throwError "schema argument is not a unary function"
  withLocalDecl name bi domain fun x => do
    let domainGuard ← sourceTypeGuard domain (cv y)
    let (value,typed) ← withReader (fun ctx => { ctx with
        sets := if domain.isProp then ctx.sets else (x.fvarId!,y) :: ctx.sets,
        propValues := if domain.isProp then (x.fvarId!,y) :: ctx.propValues else ctx.propValues,
        hyps := match domainGuard with | some guard => ctx.hyps.push (x.fvarId!,guard) | none => ctx.hyps }) do
      let body := (mkApp argument x).headBeta
      let value ← lC body
      let type ← inferType body
      let some guard ← sourceTypeGuard type value | throwError "schema range needs no typing contract"
      let typed ← sourceGuardPf body
      return (value,← coerce typed guard)
    let wrapped := match domainGuard with
      | some guard => gAll y (gImp guard typed)
      | none => gAll y typed
    coerce wrapped (contract.substVar F value)

/-- The actual guarded choice predicate holds of the selected set. This keeps
the witness-domain conjunct: it is evidence, not a property of arbitrary gch. -/
partial def choiceWitnessPf (selected : Expr) : PM Pf := do
  let selected := selected.headBeta
  unless selected.isAppOfArity ``Classical.choose 3 do
    throwError "expected a source Classical.choose application: {selected}"
  -- Validate the witness domain through the production value boundary first.
  let C ← lC selected
  let hp ← exposePf (← lPf selected.getAppArgs[2]!)
  let .app "ex" [.var x, P] := hp.stmt | throwError "choose_spec of {hp.stmt}"
  let P' ← (M.freshen (fun b => modifyGet fun n => (s!"{b.takeWhile Char.isAlpha}{n}", n + 1)) P : StateRefT Nat MetaM M)
  let E : M := .app "gch" [.app "ab" [.var x, P']]
  let y ← freshP "w"
  let P1 ← (M.freshen (fun b => modifyGet fun n => (s!"{b.takeWhile Char.isAlpha}{n}", n + 1)) P : StateRefT Nat MetaM M)
  let Py := P1.subst x (cv y)
  let sb ← eqv [(x, cv y, "cveq")] P Py
  let E0 : M := .app "gch" [.app "ab" [.var x, P]]
  let toE := s!"(eqstrd anr (a1i (trud {← eqv [] E0 E})))"
  let rw ← eqv [(y, E, toE)] Py (P1.subst x E)
  let step := s!"(mpbid {rw} (sylib (!! sbe {x} {sb}) (sylc (!! gchab {x}) (anwl {hp.pf}) anr)))"
  let r : Pf := ⟨P1.subst x E,s!"(mpi (!! ax_gch1 {y}) (!! eexda {y} {step}))"⟩
  coerce r (P.subst x C)

/-- Source-aware natural typing can recover a selected witness's guard from
its existential proof. The M-only generator still rejects arbitrary gch. -/
partial def natExprPf (term : Expr) : PM Pf := do
  let term := term.headBeta
  let C ← lC term
  if term.isAppOfArity ``Classical.choose 3 then
    coerce (← gLeft (← choiceWitnessPf term)) (naturalGuard C)
  else if term.isAppOfArity ``Nat.succ 1 then
    let A ← lC term.getAppArgs[0]!
    let h ← natExprPf term.getAppArgs[0]!
    return ⟨naturalGuard C,s!"(mpd {h.pf} (a1i (nomc_succ_class {← issetPf A})))"⟩
  else
    if let .fvar id := term.getAppFn then
      if (← read).schemas.lookup id |>.isSome then
        let #[argument] := term.getAppArgs | throwError "typed schema application must be unary"
        let type ← inferType argument
        let value ← match C with
          | .app "sbs" [.var t,_,_] => pure (cv t)
          | .app "sbsc" [_,value,_] => pure value
          | _ => lC argument
        if let some guard ← sourceTypeGuard type value then
          let evidence ← sourceGuardPf argument
          let evidence ← coerce evidence guard
          let localId ← mkFreshFVarId
          let result ← withReader (fun ctx => {ctx with hyps := ctx.hyps.push (localId,guard)}) (natPf C)
          return ⟨result.stmt,s!"(mpd {evidence.pf} (exp {result.pf}))"⟩
    natPf C

/-- Preserve an actual finite result carrier through the represented natural
iteration. The source step supplies the local preservation proof; neither a
schema's range nor the previous result's membership is assumed globally. -/
partial def finiteNatRecTypingPf? (term : Expr) : PM (Option Pf) := do
  let recursion ← if term.isAppOfArity ``Nat.rec 4 then pure (some term) else do
    if let some view ← sourceNatRecView? term then pure (some view.value)
    else if let some view ← sourceNatProjectionView? term then pure (some view.value)
    else pure none
  let some recursion := recursion | return none
  unless recursion.isAppOfArity ``Nat.rec 4 do return none
  unless ← natPreludeAvailable.get do
    throwError "finite-result recursion typing requires emitted recursion-nat.mm1"
  let value ← lC recursion
  let .app "nrc" [.var n,.var r,F,Z,index] := value |
    throwError "finite-result recursion lost its represented iteration"
  let some carrier ← finiteCarrier? (← inferType term) | return none
  let ctx ← read
  let arguments := recursion.getAppArgs
  let base ← coerce (← sourceGuardPf arguments[1]!) (wcel Z carrier)
  let argument ← natExprPf arguments[3]!
  let step ← lambdaTelescope (← etaExpand arguments[2]!) fun fields body => do
    unless fields.size == 2 do throwError "finite-result recursion step shape"
    let indexGuard := naturalGuard (cv n)
    let previousGuard := wcel (cv r) carrier
    withReader (fun c => {c with
        sets := (fields[1]!.fvarId!,r) :: (fields[0]!.fvarId!,n) :: c.sets,
        hyps := (c.hyps.push (fields[0]!.fvarId!,indexGuard)).push (fields[1]!.fvarId!,previousGuard)}) do
      coerceProof (← sourceGuardPf body) (wcel F carrier)
  let preservationStatement := wal n (wal r (wi (naturalGuard (cv n))
    (wi (wcel (cv r) carrier) (wcel F carrier))))
  let preservation ← saveNrcProof (wi ctx.G preservationStatement)
    s!"(!! iald {n} (!! iald {r} (exp (exp {step.pf}))))"
  let total ← nrcStepSethood n r F
  let proof ← saveNrcProof (wi ctx.G (wcel value carrier))
    s!"(!! nrc_member_core {n} {r} {← issetPf Z} {total} {base.pf} {preservation} {← issetPf index} {argument.pf})"
  return some (← coerce ⟨wcel value carrier,proof⟩ (wcel (← lC term) carrier))

/-- Evidence for the same supported-type guard used by value lowering. -/
partial def sourceGuardPf (term : Expr) : PM Pf := do
  let term := headBetaNF (← instantiateMVars term)
  let type ← inferType term
  if ← isNat type then return ← natExprPf term
  if type.isProp then return ← propGuardPf term
  if (← finiteData? type).isSome then
    let value ← lC term
    let some carrier ← finiteCarrier? type | throwError "finite result has no source carrier"
    let target := wcel value carrier
    let ctx ← read
    if let some position := ctx.hyps.findIdx? (·.2 == target) then
      return ⟨target,proj (ctx.hyps.size - 1 - position)⟩
    if value matches .app "sbs" _ | .app "sbsc" _ then
      let #[argument] := term.getAppArgs | throwError "typed finite schema application must be unary"
      let actual ← match value with
        | .app "sbs" [.var name,_,_] => pure (cv name)
        | .app "sbsc" [_,actual,_] => pure actual
        | _ => lC argument
      if let some guard ← sourceTypeGuard (← inferType argument) actual then
        let evidence ← coerce (← sourceGuardPf argument) guard
        let localId ← mkFreshFVarId
        let result ← withReader (fun c => {c with hyps := c.hyps.push (localId,guard)}) (schemaResultPf value)
        return ⟨result.stmt,s!"(mpd {evidence.pf} (exp {result.pf}))"⟩
      return ← schemaResultPf value
    if let some reduction ← sourceIotaView? term then return ← coerce (← sourceGuardPf reduction.value) target
    if let some proof ← finiteNatRecTypingPf? term then return proof
    if let some proof ← finiteRecursorProof? term true then return proof
    if let some expanded ← deltaExpand? term then return ← coerce (← sourceGuardPf expanded) target
    return ← finiteValueTypingPf term
  if ← Meta.isProp type then
    let ctx ← read
    let some sourceInstance := ctx.setTheory | throwError "source instance unavailable for proof-domain typing"
    let evidence ← mkAppOptM `ConLeche.SetTheory.pt_mem_truthVal
      #[some ctx.V,some sourceInstance,some type,some term]
    return ← lPf evidence
  throwError "source value has no nontrivial represented typing guard: {type}"

/-- A bound proposition value needs its recorded universe guard. A formula
is represented by its source truthVal, whose typing has a source proof. -/
partial def propGuardPf (proposition : Expr) : PM Pf := do
  let C ← lC proposition
  let guard ← propGuard C
  let ctx ← read
  if let some i := ctx.hyps.findIdx? (·.2 == guard) then
    return ⟨guard,proj (ctx.hyps.size - 1 - i)⟩
  if proposition.headBeta.isAppOfArity ``Classical.choose 3 then
    return ← coerce (← gLeft (← choiceWitnessPf proposition)) guard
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
      -- A selected Prop retains a native gch, whose freshly lowered predicate
      -- may differ only by bound names. Reconcile that with a checked proof.
      let _ ← eqv [] guard (← propGuard C)
      let h ← coerce (← propGuardPf t) guard
      return ⟨B,s!"(mpd {h.pf} {r.pf})"⟩
    if ← isNat (← inferType t) then
      let C ← lC t
      let .app "im" [guard,B] := r.stmt
        | throwError "natural quantifier has no membership guard: {r.stmt}"
      unless guard == naturalGuard C do throwError "unexpected natural guard: {guard}"
      let h ← natExprPf t
      return ⟨B,s!"(mpd {h.pf} {r.pf})"⟩
    if (← finiteData? (← inferType t)).isSome then
      let .app "im" [guard,B] := r.stmt | throwError "finite quantifier has no carrier guard"
      let evidence ← coerce (← sourceGuardPf t) guard
      return ⟨B,s!"(mpd {evidence.pf} {r.pf})"⟩
    return r
  catch ex => throwError "instantiating {x} in {P}: {ex.toMessageData}"

partial def inst' (p : Pf) (x : String) (P : M) (t : Expr) : PM Pf := do
  instClass p x P (← lC t)

/-- Instantiate pure target set quantification at a represented class, without
confusing the host Lean datatype with the ambient source V. -/
partial def instClass (p : Pf) (x : String) (P C : M) : PM Pf := do
  let p := { p with pf := s!"\{{p.pf} : $ {wi (← read).G p.stmt} $}" }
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
    unless ← isProof a do
      let _ ← sourceTypeGuard (← inferType a) (cv "sourceArgument")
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
  let major ← exposePf major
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
    if (← isNat (← inferType a)) || (← finiteData? (← inferType a)).isSome then
      let .app "an" [guard,R] := T | throwError "natural existential has no membership conjunct"
      let some expected ← sourceTypeGuard (← inferType a) (cv y) | throwError "existential witness needs no guard"
      let _ ← eqv [] guard expected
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
  let stepAt ← gInst step m
  let guard := naturalGuard (cv m)
  let guardId ← mkFreshFVarId
  let converted ← withReader (fun ctx => {ctx with hyps := ctx.hyps.push (guardId,guard)}) do
    coerce (← gMp (gLift stepAt) (gAssume guard)) (wi Pm Ps)
  let step := gImp guard converted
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
    -- Reduce beta redexes inside binders too. An ignored proof argument may
    -- occur syntactically in a redex while the proposition is nondependent.
    let proposition ← Lean.Core.betaReduce (mkApp motive x)
    unless ← Meta.isProp proposition do throwError "Nat.rec supports Prop motives only"
    let n ← freshP "n"
    let P ← withReader (fun c => { c with sets := (x.fvarId!,n) :: c.sets }) (lowerProofType proposition)
    let target ← lowerProofType (← inferType e)
    natInductionProof n P (← lPf zero) (← lPf succ) t target

/-- The checked ordinal successor rule, instantiated at genuinely natural
source arguments. The member argument itself remains an explicit premise. -/
partial def natSuccessorOrderPf (left right : Expr) : PM Pf := do
  let n ← freshP "orderIndex"; let m ← freshP "orderUpper"
  let j ← freshP "orderMember"; let k ← freshP "orderNext"
  let member := wcel (cv j) (cv m)
  let next := wcel (.app "nsc" [cv j]) (.app "nsc" [cv m])
  let all : Pf := ⟨wal m (wi (naturalGuard (cv m)) (wal j (wi member next))),
    s!"(a1i (!! nr_nat_successor_closed {n} {m} {j} {k}))"⟩
  let upper ← applyArgs all [right]
  let .app "al" [.var binder,body] := upper.stmt | throwError "successor order lost its member quantifier"
  inst' upper binder body left

/-- Prove a bound for the actual native maximum target using its checked
conditional class and guarded finite-ordinal trichotomy. -/
partial def natMaximumBoundPf (left right : Expr) (target : M) : PM Pf := do
  let A ← lC left; let B ← lC right
  let .app "or" [.app "wcel" [operand,maximum],.app "eqs" [operand',maximum']] := target |
    throwError "native maximum bound has an unexpected order target"
  unless operand == operand' && maximum == maximum' && (operand == A || operand == B) do
    throwError "native maximum bound operands do not match"
  let condition := wo (wcel A B) (wceq A B)
  unless maximum == .app "ifc" [condition,B,A] do
    throwError "native maximum has no supported conditional target: {maximum}"
  let positiveId ← mkFreshFVarId
  let positive ← withReader (fun ctx => {ctx with hyps := ctx.hyps.push (positiveId,condition)}) do
    let branch := wo (wcel operand B) (wceq operand B)
    let witness : Pf := ⟨branch,if operand == A then "anr" else "(syl orr eqsidd)"⟩
    let conversion ← eqvCong maximum B "(syl ifpos anr)" target branch
    return ({stmt := target,pf := s!"(mpbird {conversion} {witness.pf})"} : Pf)
  let negativeId ← mkFreshFVarId
  let negative ← withReader (fun ctx => {ctx with hyps := ctx.hyps.push (negativeId,wn condition)}) do
    let branch := wo (wcel operand A) (wceq operand A)
    let witness ← if operand == A then pure (⟨branch,"(syl orr eqsidd)"⟩ : Pf) else do
      let source := mkApp2 (mkConst ``Nat.lt_trichotomy) left right
      let cases ← lConst' ``Nat.lt_trichotomy #[left,right] source
      let impossibleLess := "(exp (syl efal (sylc absurd (anwl anr) (syl orl anr))))"
      let impossibleEqual := "(exp (syl efal (sylc absurd (anwl anr) (syl orr anr))))"
      pure (⟨branch,s!"(mpd {cases.pf} (eord {impossibleLess} (eord {impossibleEqual} (a1i orl))))"⟩ : Pf)
    let conversion ← eqvCong maximum A "(syl ifneg anr)" target branch
    return ({stmt := target,pf := s!"(mpbird {conversion} {witness.pf})"} : Pf)
  return ⟨target,s!"(mpi (! em $ {condition} $) (eord (exp {positive.pf}) (exp {negative.pf})))"⟩

/-- Recover primitive proof induction from a course-of-values step only when
its actual reduced source body uses the immediate predecessor, not the tail
of the history. The complete reconstructed source proof is kernel-checked. -/
partial def natBrecProof (motive t minor e : Expr) : PM Pf := do
  let zero := mkNatLit 0
  let belowZero ← mkAppOptM ``Nat.below #[some motive,some zero]
  let zeroType ← withOptions (·.setBool `smartUnfolding false) do
    withTransparency .all (whnf belowZero)
  unless zeroType.isConstOf ``PUnit do throwError "unexpected natural-history zero type: {zeroType}"
  let zeroUnit := mkConst ``PUnit.unit zeroType.constLevels!
  let base ← withOptions (·.setBool `smartUnfolding false) do
    withTransparency .all (mkAppM' minor #[zero,zeroUnit])
  let base ← Lean.Meta.reduce base (explicitOnly := false) (skipProofs := false)
  let step ← withLocalDeclD `predecessor (mkConst ``Nat) fun n => do
    let proposition ← Lean.Core.betaReduce (mkApp motive n)
    unless ← Meta.isProp proposition do
      throwError "course-of-values proof recursion requires a proposition-valued motive"
    withLocalDeclD `previous proposition fun previous => do
      let below ← mkAppOptM ``Nat.below #[some motive,some n]
      withLocalDeclD `historyTail below fun tail => do
        let history ← mkAppM ``PProd.mk #[previous,tail]
        let successor ← withOptions (·.setBool `smartUnfolding false) do
          withTransparency .all (mkAppM' minor #[mkApp (mkConst ``Nat.succ) n,history])
        let successor ← Lean.Meta.reduce successor (explicitOnly := false) (skipProofs := false)
        if successor.containsFVar tail.fvarId! then
          throwError "course-of-values proof step uses history beyond the immediate predecessor"
        mkLambdaFVars #[n,previous] successor
  let primitive ← mkAppOptM ``Nat.rec #[some motive,some base,some step,some t]
  let expected ← inferType e
  let checked ← mkAppOptM ``id #[some expected,some primitive]
  checkWithKernel checked
  natRecProof motive base step t e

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

/-- A source equality may have a computationally reflexive statement even
when its proof transports through data outside the represented fragment.
Check the replacement against the original source type, then validate and
lower its endpoints through the ordinary equality interface. -/
partial def sourceReflexivityProof? (expression : Expr) : PM (Option Pf) := do
  if expression.getAppFn.isConstOf ``Eq.refl then return none
  let expected ← instantiateMVars (← inferType expression)
  if expected.hasMVar then return none
  let some (endpointType,left,right) := (← whnf expected).eq? | return none
  unless ← withNewMCtxDepth (isDefEq left right) do return none
  let reflexivity ← mkEqRefl left
  let replacement ← mkAppOptM ``id #[some expected,some reflexivity]
  checkWithKernel replacement
  -- Validate the original equality, including both endpoint values and their
  -- source type. Definitional reflexivity does not admit a new data carrier.
  let target ← lowerProofType expected
  let endpointType ← whnf endpointType
  -- Pointwise function equality has its own proof interface; ordinary
  -- Eq.refl lowering only supplies scalar and proposition reflexivity.
  unless endpointType.isProp || (← isV endpointType) || (← isNat endpointType) ||
      (← finiteData? endpointType).isSome do return none
  try
    let proof ← lConst ``Eq.refl reflexivity.getAppArgs reflexivity
    return some (← coerceProof proof target)
  catch _ => return none

/-- Discharge a supported scalar/proposition equality through checked contextual
computations of its actual endpoints. The source proof's intermediate types
are irrelevant when this independently proves its original statement. -/
partial def sourceComputationEqualityProof? (expression : Expr) : PM (Option Pf) := do
  if expression.getAppFn.isConstOf ``Eq.refl then return none
  let expected ← instantiateMVars (← inferType expression)
  if expected.hasMVar then return none
  let some (type,_,_) := (← whnf expected).eq? | return none
  let propositionEquality := (← whnf type).isProp
  unless propositionEquality || (← isV type) || (← isNat type) || (← finiteData? type).isSome do return none
  -- Both endpoint values, their type, and the exact source instance must pass
  -- the production boundary before trying any target computation proof.
  let target ← lowerProofType expected
  let .app relation [left,right] := target | return none
  unless relation == (if propositionEquality then "iff" else "eqs") do return none
  try
    let views ← sourceFiniteProofViews expected (← read).finiteProofViews
    withReader (fun ctx => {ctx with finiteProofViews := views}) do
      let (leftNrc,leftNrcProof) ← normalizeNrc left
      let (rightNrc,rightNrcProof) ← normalizeNrc right
      let mut left' := leftNrc
      let mut right' := rightNrc
      let mut leftProof := leftNrcProof
      let mut rightProof := rightNrcProof
      let trans := if propositionEquality then "bitrd" else "eqstrd"
      for view in views do
        let (normalized,proof) ← normalizeFiniteExpr view left'
        left' := normalized
        leftProof := s!"({trans} {leftProof} {proof})"
        let (normalized,proof) ← normalizeFiniteExpr view right'
        right' := normalized
        rightProof := s!"({trans} {rightProof} {proof})"
      if left == left' && right == right' then return none
      let middle ← eqv [] left' right'
      let backward := if propositionEquality then "bitr4d" else "eqstr4d"
      let proof ← saveNrcProof (wi (← read).G target)
        s!"({backward} ({trans} {leftProof} {middle}) {rightProof})"
      return some ⟨target,proof⟩
  catch _ => return none

partial def lPfRaw (e : Expr) : PM Pf := do
  let e := (← instantiateMVars e).headBeta
  if let some proof ← sourceReflexivityProof? e then return proof
  if let some proof ← sourceComputationEqualityProof? e then return proof
  -- Preserve the checked course-of-values proof view before a wrapper's
  -- definitional reduction exposes its internal history-product projection.
  if e.getAppFn.isConstOf ``Nat.brecOn && e.getAppNumArgs >= 3 then
    return ← lConst ``Nat.brecOn e.getAppArgs e
  if let some computation ← sourceIotaView? e then return ← lPf computation.value
  if let some proof ← finiteRecursorProof? e then return proof
  if let some proof ← finiteProjectionProof? e then return proof
  let sourceType ← inferType e
  if sourceType.isAppOfArity ``HEq 4 then
    let normalized ← lP sourceType
    unless normalized == wtru do throwError "proof HEq did not have a checked truth normalization"
    return ⟨normalized,"(a1i itru)"⟩
  if let some proof ← modelLawProof? e then return proof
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
    else if let some carrier ← finiteCarrier? ty then
      withLocalDecl n bi ty fun x => do
        let nm ← freshP "value"
        let guard := wcel (cv nm) carrier
        withReader (fun c => {c with sets := (x.fvarId!,nm) :: c.sets,hyps := c.hyps.push (x.fvarId!,guard)}) do
          let result ← lPf (body.instantiate1 x)
          return ⟨wal nm (wi guard result.stmt),s!"(!! iald {nm} (exp {result.pf}))"⟩
    else if ← Meta.isProp ty then
      let T ← lowerProofType ty
      withLocalDecl n bi ty fun h => do
        withReader (fun c => { c with hyps := c.hyps.push (h.fvarId!, T) }) do
          let r ← lPf (body.instantiate1 h)
          -- `fun h => (… : False)` proves a negation
          if r.stmt == wfal then
            return { stmt := wn T, pf := s!"(sylib imfal (exp {r.pf}))" }
          return { stmt := wi T r.stmt, pf := s!"(exp {r.pf})" }
    else
      let _ ← sourceTypeGuard ty (cv "sourceLambda")
      throwError "unsupported source lambda domain: {ty}"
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
  | .proj _ _ _ => throwError "unsupported source proof projection: {e}"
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
    | ``Eq.ndrec | ``Eq.rec | ``Or.casesOn | ``Or.elim | ``Or.rec | ``Exists.casesOn | ``Exists.elim | ``Exists.rec
    | ``And.casesOn | ``And.rec | ``Eq.mpr | ``Eq.mp | ``False.elim | ``absurd | ``id | ``Iff.mp | ``Iff.mpr
    | ``And.left | ``And.right
    | ``Classical.choose_spec | ``Nat.rec | ``Nat.brecOn => some (match c with
      | ``Eq.ndrec | ``Eq.rec | ``Or.casesOn | ``Or.elim | ``Or.rec => 6
      | ``Exists.casesOn | ``Exists.elim | ``Exists.rec | ``And.casesOn | ``And.rec => 5
      | ``Eq.mpr | ``Eq.mp | ``absurd | ``Iff.mp | ``Iff.mpr => 4
      | ``And.left | ``And.right => 3
      | ``Classical.choose_spec => 3
      | ``Nat.rec => 4
      | ``Nat.brecOn => 3
      | _ => 2)
    | _ => none
  -- under-applied introduction rules (used as functions): eta-expand
  let fullArity : Option Nat := match c with
    | ``Or.inl | ``Or.inr => some 3 | ``And.intro | ``Iff.intro | ``Exists.intro => some 4
    | ``id => some 2 | ``Nat.rec => some 4 | ``Nat.brecOn => some 3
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
  | ``Or.rec, 6 => lConst' ``Or.casesOn #[a 0,a 1,a 2,a 5,a 3,a 4] e
  | ``Exists.rec, 5 => lConst' ``Exists.casesOn #[a 0,a 1,a 2,a 4,a 3] e
  | ``And.rec, 5 => lConst' ``And.casesOn #[a 0,a 1,a 2,a 4,a 3] e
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
    let target ← lP (← inferType e)
    withLocalDeclD `congrIndex (a 0) fun x => do
      let n ← freshP "x"
      if (← isV (a 0)) || (← isNat (a 0)) || (a 0).isProp || (← finiteData? (a 0)).isSome then
        let guard ← sourceTypeGuard (a 0) (cv n)
        let h ← withReader (fun ctx => { ctx with
          sets := if (a 0).isProp then ctx.sets else (x.fvarId!,n) :: ctx.sets,
          propValues := if (a 0).isProp then (x.fvarId!,n) :: ctx.propValues else ctx.propValues,
          hyps := match guard with | some p => ctx.hyps.push (x.fvarId!,p) | none => ctx.hyps }) do
             lPf (mkApp (a 3) x)
        let .app "iff" [P,Q] := h.stmt | throwError "forall_congr: {h.stmt}"
        let (P,Q,pf) := match guard with
          | some p => (wi p P,wi p Q,s!"(imeq2da {h.pf})")
          | none => (P,Q,h.pf)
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
  | ``Nat.brecOn, 3 => natBrecProof (a 0) (a 1) (a 2) e
  | ``Nat.succ_pos, 1 =>
    let n ← freshP "zeroIndex"; let m ← freshP "positiveIndex"
    let body := wi (naturalGuard (cv m)) (wcel (.app "nzc" []) (.app "nsc" [cv m]))
    coerce (← applyArgs ⟨wal m body,s!"(a1i (!! nr_nat_zero_in_domain {n} {m}))"⟩ [a 0])
      (← lP (← inferType e))
  | ``Nat.succ_ne_zero, 1 =>
    let positiveExpr := mkApp (mkConst ``Nat.succ_pos) (a 0)
    let positive ← lConst' ``Nat.succ_pos #[a 0] positiveExpr
    return ⟨← lP (← inferType e),s!"(syl nzc_pos_not_zero {positive.pf})"⟩
  | ``Nat.succ_lt_succ, 3 =>
    coerce (← gMp (← natSuccessorOrderPf (a 0) (a 1)) (← lPf (a 2))) (← lP (← inferType e))
  | ``Nat.succ_le_succ, 3 =>
    let h ← lPf (a 2)
    let .app "or" [less,equal] := h.stmt | throwError "natural non-strict order has no membership/equality split"
    let target ← lP (← inferType e)
    let monotone ← natSuccessorOrderPf (a 0) (a 1)
    let lessId ← mkFreshFVarId
    let branch ← withReader (fun ctx => {ctx with hyps := ctx.hyps.push (lessId,less)}) do
      let result ← gMp (gLift monotone) (gAssume less)
      return ({stmt := target,pf := s!"(syl orl {result.pf})"} : Pf)
    let equalityBranch : Pf := ⟨wi equal target,"(exp (syl orr (nsceqd anr)))"⟩
    return ⟨target,s!"(mpd {h.pf} (eord (exp {branch.pf}) {equalityBranch.pf}))"⟩
  | ``Nat.zero_le, 1 =>
    let cases ← lConst' ``Nat.eq_zero_or_pos #[a 0] (mkApp (mkConst ``Nat.eq_zero_or_pos) (a 0))
    return ⟨← lP (← inferType e),s!"(syl (eori (syl orr eqscom) orl) {cases.pf})"⟩
  | ``Nat.le_max_left, 2 | ``Nat.le_max_right, 2 =>
    natMaximumBoundPf (a 0) (a 1) (← lP (← inferType e))
  | ``Nat.exists_eq_succ_of_ne_zero, 2 =>
    let n ← freshP "predecessorIndex"; let m ← freshP "predecessorStep"
    let k ← freshP "predecessorWitness"
    let witness := fun value => wex k (wa (naturalGuard (cv k))
      (wceq value (.app "nsc" [cv k])))
    let property := wo (wceq (cv n) (.app "nzc" [])) (witness (cv n))
    let base : Pf := ⟨property.subst n (.app "nzc" []),"(syl orl eqsidd)"⟩
    let successor := M.app "nsc" [cv m]
    let body := wa (naturalGuard (cv k)) (wceq successor (.app "nsc" [cv k]))
    let conversion ← eqv [(k,cv m,"cveq")] body (body.subst k (cv m))
    let point := s!"(syl orr (syl (!! iexe {k} {conversion}) (iand (anwl anr) eqsidd)))"
    let step : Pf := ⟨wal m (wi (naturalGuard (cv m))
      (wi (property.subst n (cv m)) (property.subst n successor))),
      s!"(!! iald {m} (exp (exp {point})))"⟩
    let cases ← natInductionProof n property base step (a 0) (property.subst n (← lC (a 0)))
    let negative ← lPf (a 1)
    let impossible := s!"(exp (syl efal (sylc absurd (anwl {negative.pf}) anr)))"
    coerce ⟨witness (← lC (a 0)),s!"(mpd {cases.pf} (eord {impossible} idd))"⟩ (← lP (← inferType e))
  | ``Nat.lt_trichotomy, 2 =>
    unless ← natPreludeAvailable.get do
      throwError "natural trichotomy requires the checked finite-ordinal induction fragment"
    -- Lower the actual native theorem type first, including native LT guards.
    let target ← lP (← inferType e)
    let n ← freshP "triIndex"; let m ← freshP "triStep"
    let x ← freshP "triLeft"; let y ← freshP "triRight"
    let u ← freshP "triZero"; let v ← freshP "triUpper"
    let j ← freshP "triMember"; let k ← freshP "triSuccessor"
    let order := wo (wcel (cv x) (cv m))
      (wo (wceq (cv x) (cv m)) (wcel (cv m) (cv x)))
    let all : Pf := ⟨wal m (wi (naturalGuard (cv m))
      (wal x (wi (naturalGuard (cv x)) order))),
      s!"(a1i (!! nr_nat_trichotomy {n} {m} {x} {y} {u} {v} {j} {k}))"⟩
    -- Each instantiation discharges its real natural guard, including choices.
    coerce (← applyArgs all [a 1,a 0]) target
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
  | ``Nat.le_zero, 1 =>
    return ⟨← lP (← inferType e),
      "(a1i (ibii (eori (syl efal (mpbir imfal nzc_no_members)) id) orr))"⟩
  | ``Nat.lt_succ_of_le, 3 =>
    let A ← lC (a 0)
    let premise ← lPf (a 2)
    return ⟨← lP (← inferType e),s!"(mpbird (a1i (nsc_mem {← issetPf A})) {premise.pf})"⟩
  | ``Nat.lt_succ_iff_lt_or_eq, 2 | ``Nat.lt_succ_iff, 2 =>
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
        pure (gAnd (← natExprPf (a 2)) hp)
      else if (← finiteData? (a 0)).isSome then do
        let .app "an" [guard,R] := Q | throwError "finite existential has no carrier conjunct"
        let some expected ← sourceTypeGuard (a 0) (cv x) | throwError "finite existential typing guard unavailable"
        let _ ← eqv [] guard expected
        let hp ← coerce ph (R.subst x C)
        pure (gAnd (← sourceGuardPf (a 2)) hp)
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
    if (← isV (a 0)) || (← isNat (a 0)) || (← finiteData? (a 0)).isSome then let C ← lC (a 1); return { stmt := wceq C C, pf := "eqsidd" }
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
    if (← isV (a 0)) || (← isNat (a 0)) || (← finiteData? (a 0)).isSome then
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
      let resultType ← inferType (mkApp f' ca[2]!)
      return ← lConst' ``congrArg #[ca[0]!, resultType, ca[2]!, ca[3]!, f', ca[5]!] e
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
      let resultType1 ← inferType (mkApp lam1 ca[2]!)
      let resultType2 ← inferType (mkApp lam2 (a 4))
      let p1 ← lConst' ``congrArg #[ca[0]!, resultType1, ca[2]!, ca[3]!, lam1, ca[5]!] e
      let p2 ← lConst' ``congrArg #[(a 0), resultType2, (a 4), (a 5), lam2, (a 7)] e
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
    let selected ← mkAppOptM ``Classical.choose #[some (a 0),some (a 1),some (a 2)]
    let full ← choiceWitnessPf selected
    let r ← if (a 0).isProp || (← isNat (a 0)) then gRight full else pure full
    coerce r (← lP (← inferType e))
  | ``Eq.mpr, 4 | ``Eq.mp, 4 =>
    let h ← lPf (a 2)
    let .app "iff" [x, y] := h.stmt | throwError "{c} of {h.stmt}"
    if c == ``Eq.mpr then
      let b ← coerceProof (← lPf (a 3)) y
      return { stmt := x, pf := s!"(mpbird {h.pf} {b.pf})" }
    else
      let b ← coerceProof (← lPf (a 3)) x
      return { stmt := y, pf := s!"(mpbid {h.pf} {b.pf})" }
  | ``congrArg, 6 =>
    -- `congrArg (f : α → β) (h : s = t) : f s = f t`, for `α` either `V` or
    -- `Prop`: rewrite inside `f`'s body
    let h ← lPf (a 5)
    if let .app "al" [.var x,.app "iff" [P,Q]] := h.stmt then
      if (a 4).isAppOfArity ``Exists 1 then
        return ← coerce ⟨wb (wex x P) (wex x Q),s!"(syl (!! exeq {x}) {h.pf})"⟩
          (← lP (← inferType e))
    let _ ← sourceTypeGuard (a 0) (cv "congruenceDomain")
    let _ ← sourceTypeGuard (a 1) (cv "congruenceRange")
    let (S, T) ← match h.stmt with
      | .app "eqs" [S, T] | .app "iff" [S, T] => pure (S, T)
      | s => throwError "congrArg of {s}"
    lambdaTelescope (← etaExpand (a 4)) fun xs body => do
      let #[x] := xs | throwError "congrArg of a non-unary function {a 4} : {← inferType (a 4)}"
      let nm ← freshP "w"
      let isSet := (← isV (a 0)) || (← isNat (a 0)) || (← finiteData? (a 0)).isSome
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
          let B ← lowerProofType body
          let source := B.substVar nm S'
          let target := B.substVar nm T'
          let m ← coerceProof m source
          let conversion ← eqvCong S' T' h' source target
          coerce ⟨target,s!"(mpbid {conversion} {m.pf})"⟩ (← lowerProofType (← inferType e))
      unless (← isV ty) || (← isNat ty) || (← finiteData? ty).isSome do
        throwError "unsupported equality transport data type {ty}: source deep inductive semantics is required"
      let .app "eqs" [S, T] := h.stmt | throwError "{c} of {h.stmt}"
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        let B ← lowerProofType body
        let views ← sourceFiniteProofViews (← inferType (a 3)) (← read).finiteProofViews
        let views ← sourceFiniteProofViews body views
        let m ← try withReader (fun ctx => {ctx with finiteProofViews := views}) (coerceProof m (B.subst nm S))
          catch error => throwError "equality transport base conversion for {← inferType (a 3)}, along {← inferType (a 5)}:\nLOWERED BASE: {m.stmt}\nSUBSTITUTED MOTIVE: {B.subst nm S}\n{error.toMessageData}"
        -- `H := cv nm == S`-free route: rewrite `B[S]` to `B[T]` under `G`
        let e ← eqvRewrite S T h.pf B nm
        return { stmt := B.subst nm T, pf := s!"(mpbid {e} {m.pf})" }
  | _, _ =>
    if let .axiomInfo _ ← getConstInfo c then
      throwError "unsupported source axiom has no checked proof rule: {c}"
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
      let (S, bs, models) ← modelCitationStatement c (← inferType base)
      let rest := (args.extract 2 args.size).toList
      unless rest.length ≥ bs.size do throwError "{c}: under-applied generic theorem"
      let S0 := S
      let mut S := S
      let mut mathArgs : Array String := #[]
      let mut hypArgs : Array String := #[]
      let mut others : Array Expr := #[]
      let mut applications : Array (Sum Expr Pf) := #[]
      let mut schemaVars : List String := []
      for (b, arg) in bs.toList.zip rest do
        match b with
        | .schema p isCls dep typing =>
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
          if let (some y,some contract) := (dep,typing) then
            applications := applications.push (.inr (← schemaArgumentTypingPf arg p y contract))
        | _ =>
          others := others.push arg
          applications := applications.push (.inl arg)
      let bnd := (binders S0).eraseDups
      let pf := s!"(a1i (!! {mm0Name c} {" ".intercalate (bnd ++ hypArgs.toList)}))"
      -- A schematic function may depend on caller sets such as C or I.
      -- Keep citation binders fresh instead of capturing those dependencies.
      let cited ← alignCite { stmt := S, pf } others.toList schemaVars
      let mut result ← applyModelHeader cited models
      for application in applications do
        match application with
        | .inl argument => result ← applyArgs result [argument]
        | .inr typing =>
          result ← exposePf result
          let .app "im" [premise,body] := result.stmt | throwError "schema citation lost its typing-contract premise"
          let evidence ← coerce typing premise
          result := ⟨body,s!"(mpd {evidence.pf} {result.pf})"⟩
      applyArgs result (rest.drop bs.size)
    else if c.getPrefix == `ConLeche.SetTheory || (`ConLeche).isPrefixOf c then
      -- a con-leche theorem: instantiate `V` and the instance
      let V := (← read).V
      let _ := V
      -- A citation already carries its source universe instantiation. Fresh
      -- levels here survive inferType and make checked recursion/projection
      -- views reject the otherwise identical source call as unresolved.
      let base := mkAppN e.getAppFn (args.extract 0 2)
      let ty ← inferType base
      let (S,_,models) ← withReader (fun c => { c with cache := c.cache }) (do
        let cache ← IO.mkRef {}
        withReader (fun c => { c with cache }) (modelCitationStatement c ty))
      let bs := (binders S).eraseDups
      let p : Pf := { stmt := S, pf := s!"(a1i (!! {mm0Name c} {" ".intercalate bs}))" }
      let cited ← alignCite p (args.extract 2 args.size).toList
      applyArgs (← applyModelHeader cited models) (args.extract 2 args.size).toList
    else match ← deltaExpand? e with
      -- a definition (a `match` auxiliary, …): expand it
      | some e' => lPf e'
      | none =>
        -- Elaborator-generated proof auxiliaries are traversed through their
        -- checked source bodies; they are not independent theorem citations.
        if let .thmInfo t ← getConstInfo c then
          if t.value.sizeWithoutSharing > 8192 then
            throwError "unsupported source theorem body exceeds bounded proof traversal: {c}"
          let value := t.value.instantiateLevelParams t.levelParams e.getAppFn.constLevels!
          let proof := headBetaNF (mkAppN value args)
          let checked ← mkAppOptM ``id #[some (← inferType e),some proof]
          checkWithKernel checked
          return ← lPf proof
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
  if let some (x,A,rule) := sbscApplication P Q then
    if S == cv x && T == A then return s!"(syl {rule} {hp})"
  if let some proof ← sbscCompare P Q (S.vars ++ T.vars) (eqvCong S T hp) then return proof
  if let (.app "nrc" [.var n,.var r,F,Z,C],.app "nrc" [.var m,.var t,B,W,D]) := (P,Q) then
    let (u,v) ← nrcCommonBinders n r m t Z C W D (S.vars ++ T.vars)
    let (P',ep) ← nrcAlign n r F Z C u v
    let (Q',eq) ← nrcAlign m t B W D u v
    let .app _ [_,_,F',_,_] := P' | throwError "nrc alpha conversion"
    let .app _ [_,_,B',_,_] := Q' | throwError "nrc alpha conversion"
    let middle := s!"(!! nrceqd {u} {v} {← eqvCong S T hp F' B'} {← eqvCong S T hp Z W} {← eqvCong S T hp C D})"
    return s!"(eqstr4d (eqstrd (a1i {ep}) {middle}) (a1i {eq}))"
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
  if let some (P',pr) ← recursionUnfold P then
    let result ← eqvCong S T hp P' Q
    return if isClass P then s!"(eqstrd (a1i {pr}) {result})" else s!"(bitrd (a1i {pr}) {result})"
  if let some (Q',pr) ← recursionUnfold Q then
    let result ← eqvCong S T hp P Q'
    return if isClass Q then s!"(eqstr4d {result} (a1i {pr}))" else s!"(bitr4d {result} (a1i {pr}))"
  if let some (P',pr) ← sbStep P then
    let result ← eqvCong S T hp P' Q
    return if isClass P then s!"(eqstrd (a1i {pr}) {result})" else s!"(bitrd (a1i {pr}) {result})"
  if let some (Q',pr) ← sbStep Q then
    let result ← eqvCong S T hp P Q'
    return if isClass Q then s!"(eqstr4d {result} (a1i {pr}))" else s!"(bitr4d {result} (a1i {pr}))"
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
    let Q' := Q1.rename y x
    let first := s!"(!! aleqd {x} {← eqvCong S T hp P1 Q'})"
    return s!"(bitrd {first} (a1i (trud {← eqv [] (wal x Q') Q})))"
  | .app "imgc" [.var x, F1, A1], .app "imgc" [.var y, F2, A2] =>
    if x == y then return s!"(!! imgceqd {x} {← eqvCong S T hp F1 F2} {← eqvCong S T hp A1 A2})"
    let F' := F2.rename y x
    let first := s!"(!! imgceqd {x} {← eqvCong S T hp F1 F'} {← eqvCong S T hp A1 A2})"
    return s!"(eqstrd {first} (a1i (trud {← eqv [] (.app "imgc" [.var x,F',A2]) Q})))"
  | .app "ab" [.var x, P1], .app "ab" [.var y, Q1] =>
    if x == y then return s!"(!! abeqd {x} {← eqvCong S T hp P1 Q1})"
    let Q' := Q1.rename y x
    let first := s!"(!! abeqd {x} {← eqvCong S T hp P1 Q'})"
    return s!"(eqstrd {first} (a1i (trud {← eqv [] (.app "ab" [.var x,Q']) Q})))"
  | .app "ex" [.var x, P1], .app "ex" [.var y, Q1] =>
    if x == y then return s!"(!! exeqd {x} {← eqvCong S T hp P1 Q1})"
    let Q' := Q1.rename y x
    let first := s!"(!! exeqd {x} {← eqvCong S T hp P1 Q'})"
    return s!"(bitrd {first} (a1i (trud {← eqv [] (wex x Q') Q})))"
  | .app f as, .app g bs =>
    if f != g || as.length != bs.length then throwError "eqvCong: {P} vs {Q}"
    match ← eqdForM f with
    | some l =>
      let d? := (← defRegistry.get).byName[f]?
      let mut pairs : List (M × M × Bool) := []
      let mut i := 0
      for p in as.zip bs do
        let drop := match d? with
          | some d => d.params[i]?.map (·.2) == some "bnd"
          | none => if recursionBound f i then true else match p.1 with
            | .var v => (f.startsWith "dc_" || f.startsWith "dw_") && isBoundArg v
            | _ => false
        if !drop then pairs := pairs ++ [(p.1,p.2,recursionNative f i)]
        i := i + 1
      let native := ["wel","eq","wkp","wsng","wupr","sss","weqnt","wtgu"].contains f
      let ps ← pairs.mapM fun (a,b,isNative) =>
        if (native || isNative) && a == b then pure "eqidd" else eqvCong S T hp a b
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
      withModelAssumptions c fun model => do
        let (S, bs) ← schemaStmt ty
        let S := (wrapBinders model S "").1
        return s!"theorem {mm0Name c}{declBinders S (model ++ bs)}:\n  $ {S} $"
    (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[], auxBase := mm0Name c }).run' 0

/-- Lower a con-leche theorem to an MM1 theorem. -/
def lowerTheorem (c : Name) : MetaM String := do
  let ci ← getConstInfo c
  let some v := (match ci with | .thmInfo t => some t.value | _ => ci.value? (allowOpaque := true)) | throwError "{c} has no proof"
  let ty := ci.type
  forallTelescope ty fun xs body => do
    unless xs.size ≥ 2 do throwError "{c}: not of the form ∀ V [SetTheory V], P"
    let go : PM String := do
      withModelAssumptions c fun model =>
        introBinders (xs.extract 2 xs.size).toList model fun bs => do
          let P ← lP body
          let pf ← coerce (← lPf (mkAppN v xs).headBeta) P
          let (S, pfS) := wrapBinders bs P pf.pf
          -- An unused nullary truth parameter has no representation argument
          -- in the conclusion. Specialize its proof to truth instead of leaving
          -- an uninferable regular parameter at every citation.
          let pfS := bs.foldl (init := pfS) fun text b => match b with
            | .schema p false none _ => if S.vars.contains p then text else renameTok text p "tru"
            | _ => text
          let aux ← (← read).aux.get
          return String.join (aux.toList.map (· ++ "\n\n")) ++
            s!"theorem {mm0Name c}{declBinders S bs}:\n  $ {S} $ =\n'(trud {pfS});"
    let dbg := (← IO.getEnv "LOWER_DEBUG") == some "1"
    (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[], auxBase := mm0Name c, debugSplit := dbg }).run' 0

end Compiler
