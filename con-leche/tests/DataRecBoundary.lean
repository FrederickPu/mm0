import Compiler.Main

/-! Production data-valued Nat.rec proof fixtures. The emitted MM1 body must
be preceded by an import of recursion.mm1, including Main's real bootstrap. -/

namespace ConLeche.SetTheory

noncomputable def dataRecV {V : Type} [SetTheory V] (z : V) (n : Nat) : V :=
  Nat.rec (motive := fun _ => V) z (fun _ previous => upair previous z) n

def dataRecNat (a n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ previous => previous.succ) n

def dataRecNatIndex (a n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun i _ => i.succ) n

def dataRecNatNested (a n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun i previous => dataRecNat previous i) n

def dataRecNatFun (f : Nat → Nat) (a n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ previous => f previous) n

noncomputable def dataRecNested {V : Type} [SetTheory V] (z : V) (n : Nat) : V :=
  Nat.rec (motive := fun _ => V) z (fun i previous => dataRecV previous i) n

noncomputable def dataRecFun {V : Type} [SetTheory V] (f : V → V) (z : V) (n : Nat) : V :=
  Nat.rec (motive := fun _ => V) z (fun _ previous => f previous) n

-- Exercise equation metadata rather than an explicitly written primitive recursor.
noncomputable def dataPatternV {V : Type} [SetTheory V] (z : V) : Nat → V
  | 0 => z
  | n + 1 => upair (dataPatternV z n) z

def dataPatternNat (a : Nat) : Nat → Nat
  | 0 => a
  | n + 1 => (dataPatternNat a n).succ

noncomputable def dataPatternUnused {V : Type} [SetTheory V] (_unused z : V) : Nat → V
  | 0 => z
  | n + 1 => upair (dataPatternUnused _unused z n) z

def dataPatternChanged (a : Nat) : Nat → Nat
  | 0 => a
  | n + 1 => dataPatternChanged a.succ n

def dataPatternSkip (a : Nat) : Nat → Nat
  | 0 => a
  | 1 => a
  | n + 2 => dataPatternSkip a n

-- The wildcard equation carries an extra nonzero hypothesis in Lean's metadata.
def dataPatternGuarded (a n : Nat) : Nat :=
  match h : n with
  | 0 => a
  | k => if hk : k = 0 then a else (dataPatternGuarded a (k - 1)).succ
termination_by n
decreasing_by omega

def dataPatternBool : Nat → Bool
  | 0 => false
  | n + 1 => !(dataPatternBool n)

theorem dataPatternBool_step {V : Type} [SetTheory V] (n : Nat) :
    dataPatternBool n.succ = !(dataPatternBool n) := rfl
theorem dataPatternBool_zero {V : Type} [SetTheory V] : dataPatternBool 0 = false := rfl
theorem dataPatternBool_range {V : Type} [SetTheory V] (n : Nat)
    (all : ∀ b : Bool, b = b) : dataPatternBool n = dataPatternBool n := all _
theorem dataPatternBool_as_argument {V : Type} [SetTheory V] (f : Bool → Nat) (n : Nat) :
    f (dataPatternBool n) = 0 ∨ 0 < f (dataPatternBool n) := Nat.eq_zero_or_pos _

inductive DataTone where
  | low
  | high

def dataRecFinite (f : DataTone → DataTone) (seed : DataTone) (n : Nat) : DataTone :=
  Nat.rec (motive := fun _ => DataTone) seed (fun _ previous => f previous) n
def dataCaseFinite : Nat → DataTone → DataTone
  | 0, seed => seed
  | _ + 1, _ => .high

theorem dataRecFinite_zero {V : Type} [SetTheory V] (f : DataTone → DataTone) (seed : DataTone) :
    dataRecFinite f seed 0 = seed := rfl
theorem dataRecFinite_step {V : Type} [SetTheory V] (f : DataTone → DataTone) (seed : DataTone) (n : Nat) :
    dataRecFinite f seed n.succ = f (dataRecFinite f seed n) := rfl
theorem dataRecFinite_range {V : Type} [SetTheory V] (f : DataTone → DataTone) (seed : DataTone) (n : Nat)
    (all : ∀ b : DataTone, b = b) : dataRecFinite f seed n = dataRecFinite f seed n := all _
theorem dataRecFinite_as_argument {V : Type} [SetTheory V] (f : DataTone → DataTone) (seed : DataTone) (n : Nat)
    (all : ∀ b : DataTone, b = b) : f (dataRecFinite f seed n) = f (dataRecFinite f seed n) := all _
theorem dataRecFinite_as_index {V : Type} [SetTheory V] (f : DataTone → DataTone) (seed : DataTone) (a n : Nat)
    (all : ∀ b : DataTone, b = b) :
    dataRecFinite f seed (dataRecNat a n) = dataRecFinite f seed (dataRecNat a n) := all _
theorem dataRecFinite_nested {V : Type} [SetTheory V] (f : DataTone → DataTone) (seed : DataTone) (n m : Nat)
    (all : ∀ b : DataTone, b = b) :
    dataRecFinite f (dataRecFinite f seed n) m = dataRecFinite f (dataRecFinite f seed n) m := all _
theorem dataFiniteSchema_range {V : Type} [SetTheory V] (f : Nat → DataTone) (n : Nat)
    (all : ∀ b : DataTone, b = b) : f n = f n := all _
theorem dataRecFinite_contract {V : Type} [SetTheory V] (f : DataTone → DataTone) (seed : DataTone) (n : Nat)
    (all : ∀ b : DataTone, b = b) : dataRecFinite f seed n = dataRecFinite f seed n :=
  dataFiniteSchema_range (V := V) (dataRecFinite f seed) n all
theorem dataCaseFinite_zero {V : Type} [SetTheory V] (seed : DataTone) : dataCaseFinite 0 seed = seed := rfl
theorem dataCaseFinite_step {V : Type} [SetTheory V] (seed : DataTone) (n : Nat) :
    dataCaseFinite n.succ seed = DataTone.high := rfl
theorem dataCaseFinite_range {V : Type} [SetTheory V] (seed : DataTone) (n : Nat)
    (all : ∀ b : DataTone, b = b) : dataCaseFinite n seed = dataCaseFinite n seed := all _

inductive DataWitness (P : Prop) : Type where
  | pack (proof : P)
def dataRecWitness (P : Prop) (seed : DataWitness P) (n : Nat) : DataWitness P :=
  Nat.rec (motive := fun _ => DataWitness P) seed (fun _ previous => previous) n
theorem dataRecWitness_field {V : Type} [SetTheory V] (P : Prop) (seed : DataWitness P) (n : Nat) : P := by
  cases dataRecWitness P seed n with | pack proof => exact proof

theorem dataPatternV_zero {V : Type} [SetTheory V] (z : V) : dataPatternV z 0 = z := rfl
theorem dataPatternV_step {V : Type} [SetTheory V] (z : V) (n : Nat) :
    dataPatternV z n.succ = upair (dataPatternV z n) z := rfl
theorem dataPatternNat_zero {V : Type} [SetTheory V] (a : Nat) :
    dataPatternNat a 0 = a := rfl
theorem dataPatternNat_step {V : Type} [SetTheory V] (a n : Nat) :
    dataPatternNat a n.succ = (dataPatternNat a n).succ := rfl
theorem dataPatternNat_range {V : Type} [SetTheory V] (a n : Nat) :
    dataPatternNat a n = 0 ∨ 0 < dataPatternNat a n := Nat.eq_zero_or_pos _
theorem dataAdd_step {V : Type} [SetTheory V] (a n : Nat) :
    a + n.succ = (a + n).succ := rfl

theorem dataChoiceNat_spec {V : Type} [SetTheory V] (a : Nat) (h : ∃ n : Nat, n = a) :
    Classical.choose h = a := Classical.choose_spec h
theorem dataChoiceNat_apply {V : Type} [SetTheory V] (a : Nat) (h : ∃ n : Nat, n = a)
    (all : ∀ n : Nat, n = n) : Classical.choose h = Classical.choose h :=
  all (Classical.choose h)
theorem dataChoiceNat_repack {V : Type} [SetTheory V] (a : Nat) (h : ∃ n : Nat, n = a) :
    ∃ n : Nat, n = a := ⟨Classical.choose h,Classical.choose_spec h⟩
theorem dataChoiceNat_succ {V : Type} [SetTheory V] (a : Nat) (h : ∃ n : Nat, n = a)
    (all : ∀ n : Nat, n = n) : (Classical.choose h).succ = (Classical.choose h).succ :=
  all (Classical.choose h).succ
theorem dataChoiceNat_range {V : Type} [SetTheory V] (a : Nat) (h : ∃ n : Nat, n = a) :
    Classical.choose h = 0 ∨ 0 < Classical.choose h := Nat.eq_zero_or_pos _

theorem dataOrderTri {V : Type} [SetTheory V] (a b : Nat) :
    a < b ∨ a = b ∨ b < a := Nat.lt_trichotomy a b
theorem dataOrderTriChosen {V : Type} [SetTheory V] (a b : Nat) (h : ∃ n : Nat, n = a) :
    Classical.choose h < b ∨ Classical.choose h = b ∨ b < Classical.choose h :=
  Nat.lt_trichotomy (Classical.choose h) b
theorem dataOrderTriRec {V : Type} [SetTheory V] (a b n : Nat) :
    dataRecNat a n < b ∨ dataRecNat a n = b ∨ b < dataRecNat a n :=
  Nat.lt_trichotomy (dataRecNat a n) b

theorem dataOrderSuccLess {V : Type} [SetTheory V] (a b : Nat) (h : a < b) :
    a.succ < b.succ := Nat.succ_lt_succ h
theorem dataOrderSuccLe {V : Type} [SetTheory V] (a b : Nat) (h : a ≤ b) :
    a.succ ≤ b.succ := Nat.succ_le_succ h
theorem dataOrderSuccNonzero {V : Type} [SetTheory V] (a : Nat) :
    a.succ ≠ 0 := Nat.succ_ne_zero a
theorem dataOrderZeroLe {V : Type} [SetTheory V] (a : Nat) : 0 ≤ a := Nat.zero_le a
theorem dataOrderPredecessor {V : Type} [SetTheory V] (a : Nat) (h : a ≠ 0) :
    ∃ b : Nat, a = b.succ := Nat.exists_eq_succ_of_ne_zero h
theorem dataOrderMaxLeft {V : Type} [SetTheory V] (a b : Nat) :
    a ≤ Nat.max a b := Nat.le_max_left a b
theorem dataOrderMaxRight {V : Type} [SetTheory V] (a b : Nat) :
    b ≤ Nat.max a b := Nat.le_max_right a b

theorem dataProofHEq {V : Type} [SetTheory V] (P : Prop) (p q : P) : HEq p q :=
  proof_irrel_heq p q
theorem dataProofHEqRefl {V : Type} [SetTheory V] (P : Prop) (p : P) : HEq p p := HEq.rfl
theorem dataProofHEqContext {V : Type} [SetTheory V] (P : Prop) (p q : P) (_h : HEq p q) :
    HEq q p := proof_irrel_heq q p
theorem dataProofHEqInduction {V : Type} [SetTheory V] (P : Prop) (p : P) (n : Nat) : True :=
  (Nat.rec (motive := fun _ => ∀ q : P, HEq q p → True)
    (fun _q _h => True.intro) (fun _ _previous _q _h => True.intro) n) p (proof_irrel_heq p p)
theorem dataHEqNatRejected {V : Type} [SetTheory V] (n : Nat) : HEq n n := HEq.rfl
theorem dataHEqDifferentDataRejected {V : Type} [SetTheory V] (z : V) (n : Nat) (h : HEq z n) :
    HEq z n := h
theorem dataProofHEqDifferentProps {V : Type} [SetTheory V] (P Q : Prop)
    (p : P) (q : Q) (h : HEq p q) : HEq p q := h
theorem dataProofHEqDistinct {V : Type} [SetTheory V] (P Q : Prop) (p : P) (q : Q) :
    HEq p q := proof_irrel_heq p q
theorem dataProofHEqTransport {V : Type} [SetTheory V] (P Q : Prop)
    (h : P = Q) (p : P) (q : Q) : HEq (Eq.mp h p) q := proof_irrel_heq _ q
theorem dataProofHEqDistinctInduction {V : Type} [SetTheory V]
    (P Q : Prop) (p : P) (q : Q) (n : Nat) : True :=
  (Nat.rec (motive := fun _ => ∀ r : P, HEq r q → True)
    (fun _r _h => True.intro) (fun _ _previous _r _h => True.intro) n) p (proof_irrel_heq p q)

theorem dataRecV_zero {V : Type} [SetTheory V] (z : V) : dataRecV z 0 = z := rfl
theorem dataRecV_step {V : Type} [SetTheory V] (z : V) (n : Nat) :
    dataRecV z n.succ = upair (dataRecV z n) z := rfl
theorem dataRecV_mem {V : Type} [SetTheory V] (z : V) (n : Nat) :
    dataRecV z n ∈ˢ upair (dataRecV z n) z := mem_upair.mpr (Or.inl rfl)
theorem dataRecV_congr {V : Type} [SetTheory V] (z z' : V) (n : Nat) (h : z = z') :
    dataRecV z n = dataRecV z' n := congrArg (fun seed => dataRecV seed n) h
theorem dataRecNat_zero {V : Type} [SetTheory V] (a : Nat) : dataRecNat a 0 = a := rfl
theorem dataRecNat_step {V : Type} [SetTheory V] (a n : Nat) :
    dataRecNat a n.succ = (dataRecNat a n).succ := rfl
theorem dataRecNested_zero {V : Type} [SetTheory V] (z : V) : dataRecNested z 0 = z := rfl
theorem dataRecNested_step {V : Type} [SetTheory V] (z : V) (n : Nat) :
    dataRecNested z n.succ = dataRecV (dataRecNested z n) n := rfl
theorem dataRecNested_mem {V : Type} [SetTheory V] (z : V) (n : Nat) :
    dataRecNested z n ∈ˢ upair (dataRecNested z n) z := mem_upair.mpr (Or.inl rfl)
theorem dataRecFun_zero {V : Type} [SetTheory V] (f : V → V) (z : V) :
    dataRecFun f z 0 = z := rfl
theorem dataRecFun_mem {V : Type} [SetTheory V] (f : V → V) (z : V) (n : Nat) :
    dataRecFun f z n ∈ˢ upair (dataRecFun f z n) z := mem_upair.mpr (Or.inl rfl)

-- These applications require actual natural-result evidence, including the
-- previous-result and index guards during the local preservation proof.
theorem dataRecNat_range {V : Type} [SetTheory V] (a n : Nat) :
    dataRecNat a n = 0 ∨ 0 < dataRecNat a n := Nat.eq_zero_or_pos _
theorem dataRecNatIndex_range {V : Type} [SetTheory V] (a n : Nat) :
    dataRecNatIndex a n = 0 ∨ 0 < dataRecNatIndex a n := Nat.eq_zero_or_pos _
theorem dataRecNatIndex_step {V : Type} [SetTheory V] (a n : Nat) :
    dataRecNatIndex a n.succ = n.succ := rfl
theorem dataRecNatNested_range {V : Type} [SetTheory V] (a n : Nat) :
    dataRecNatNested a n = 0 ∨ 0 < dataRecNatNested a n := Nat.eq_zero_or_pos _
theorem dataRecNat_as_index {V : Type} [SetTheory V] (a b n : Nat) :
    dataRecNat a (dataRecNat b n) = 0 ∨ 0 < dataRecNat a (dataRecNat b n) := Nat.eq_zero_or_pos _
theorem dataRecNatFun_range {V : Type} [SetTheory V] (f : Nat → Nat) (a n : Nat) :
    dataRecNatFun f a n = 0 ∨ 0 < dataRecNatFun f a n := Nat.eq_zero_or_pos _
theorem dataRecNatFun_zero_range {V : Type} [SetTheory V] (f : Nat → Nat) (a : Nat) :
    dataRecNatFun f a 0 = 0 ∨ 0 < dataRecNatFun f a 0 := Nat.eq_zero_or_pos _

-- Generic class-schema application must support the compound previous value.
theorem dataRecFun_step {V : Type} [SetTheory V] (f : V → V) (z : V) (n : Nat) :
    dataRecFun f z n.succ = f (dataRecFun f z n) := rfl

theorem dataSchema_compound_mem {V : Type} [SetTheory V] (f : V → V) (z : V) :
    f (upair z z) ∈ˢ upair (f (upair z z)) z := mem_upair.mpr (Or.inl rfl)
theorem dataSchema_compound_congr {V : Type} [SetTheory V] (f : V → V)
    (z z' : V) (h : z = z') : f (upair z z) = f (upair z' z') :=
  congrArg (fun x => f (upair x x)) h
theorem dataSchema_concrete_call {V : Type} [SetTheory V] (z : V) :
    upair (upair z z) (upair z z) ∈ˢ upair (upair (upair z z) (upair z z)) z :=
  dataSchema_compound_mem (fun x => upair x x) z

theorem dataSchemaNat_var {V : Type} [SetTheory V] (f : Nat → Nat) (a : Nat) :
    f a = 0 ∨ 0 < f a := Nat.eq_zero_or_pos _
theorem dataSchemaNat_compound {V : Type} [SetTheory V] (f : Nat → Nat) (a : Nat) :
    f a.succ = 0 ∨ 0 < f a.succ := Nat.eq_zero_or_pos _
theorem dataSchemaNat_nested {V : Type} [SetTheory V] (f : Nat → Nat) (a : Nat) :
    f (f a) = 0 ∨ 0 < f (f a) := Nat.eq_zero_or_pos _
theorem dataSchemaNat_concrete {V : Type} [SetTheory V] (a : Nat) :
    a.succ.succ = 0 ∨ 0 < a.succ.succ := dataSchemaNat_compound (V := V) Nat.succ a
theorem dataSchemaNat_captured {V : Type} [SetTheory V] (a b : Nat) :
    dataRecNat a b.succ = 0 ∨ 0 < dataRecNat a b.succ :=
  dataSchemaNat_compound (V := V) (fun n => dataRecNat a n) b
theorem dataSchemaNat_forward {V : Type} [SetTheory V] (f : Nat → Nat) (a : Nat) :
    f a.succ = 0 ∨ 0 < f a.succ := dataSchemaNat_compound (V := V) f a
theorem dataSchemaNat_recArgument {V : Type} [SetTheory V] (f : Nat → Nat) (a n : Nat) :
    f (dataRecNat a n) = 0 ∨ 0 < f (dataRecNat a n) := Nat.eq_zero_or_pos _
theorem dataSchemaVNat_compound {V : Type} [SetTheory V] (f : V → Nat) (z : V) :
    f (upair z z) = 0 ∨ 0 < f (upair z z) := Nat.eq_zero_or_pos _
theorem dataSchemaPropNat {V : Type} [SetTheory V] (f : Prop → Nat) (P : Prop) :
    f P = 0 ∨ 0 < f P := Nat.eq_zero_or_pos _
theorem dataSchemaPropNat_concrete {V : Type} [SetTheory V] (P : Prop) :
    (0 : Nat) = 0 ∨ 0 < 0 := dataSchemaPropNat (V := V) (fun _ => 0) P
theorem dataSchemaPropNat_choice {V : Type} [SetTheory V] (f : Prop → Nat) (h : ∃ P : Prop, P) :
    f (Classical.choose h) = 0 ∨ 0 < f (Classical.choose h) := Nat.eq_zero_or_pos _
theorem dataSchemaFiniteDomainUnused {V : Type} [SetTheory V] (_f : Bool → Nat) : True := True.intro
theorem dataSchemaDependentBad {V : Type} [SetTheory V] (_f : (n : Nat) → Fin n) : True := True.intro

end ConLeche.SetTheory

open Lean Meta Elab Command Compiler
run_cmd liftTermElabM do
  -- Check the production helper's actual proof, including open source parameters.
  for name in #[`ConLeche.SetTheory.dataPatternV, `ConLeche.SetTheory.dataPatternNat,
      `ConLeche.SetTheory.natIter, `Nat.add, `ConLeche.SetTheory.dataPatternBool,
      `ConLeche.SetTheory.dataCaseFinite] do
    let ci ← getConstInfo name
    let fn := mkConst name (ci.levelParams.map Level.param)
    Lean.Meta.forallTelescopeReducing (← Lean.Meta.inferType fn) fun args _ => do
      let call := mkAppN fn args
      let some view ← sourceNatRecView? call | do
        let equations ← Lean.Meta.getEqnsFor? name
        let mut details := m!""
        for eqn in equations.getD #[] do
          let ci ← getConstInfo eqn
          details := details ++ m!"\n{eqn}: {ci.type}"
        throwError "missing production Nat recursion view: {call}{details}"
      unless view.value.isAppOf ``Nat.rec do throwError "nonprimitive recursion view: {name}"
      if name == `ConLeche.SetTheory.dataCaseFinite then
        unless view.value.getAppArgs[3]! == args[0]! do
          throwError "case split did not select the non-final Nat argument"
      if view.value.hasMVar || view.equality.hasMVar then throwError "unresolved recursion view: {name}"
      unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType view.equality) (← Lean.Meta.mkEq call view.value) do
        throwError "incorrect source equality: {name}"
      Lean.Meta.checkWithKernel (← Lean.Meta.mkLambdaFVars args view.equality)
      liftM (IO.println s!"-- Source checked recursion view: {name}")
  for name in #[`ConLeche.SetTheory.dataPatternChanged, `ConLeche.SetTheory.dataPatternSkip,
      `ConLeche.SetTheory.dataPatternGuarded] do
    let ci ← getConstInfo name
    let fn := mkConst name (ci.levelParams.map Level.param)
    Lean.Meta.forallTelescopeReducing (← Lean.Meta.inferType fn) fun args _ => do
      if (← sourceNatRecView? (mkAppN fn args)).isSome then
        throwError "unsupported recursion shape accepted: {name}"
      liftM (IO.println s!"-- REJECT source recursion shape: {name}")
  -- Pin the reason this fixture exercises the unproved-hypothesis boundary.
  let some equations ← Lean.Meta.getEqnsFor? `ConLeche.SetTheory.dataPatternGuarded |
    throwError "missing guarded equation metadata"
  let mut hasExtraHypothesis := false
  for eqn in equations do
    let ci ← getConstInfo eqn
    let extra ← Lean.Meta.forallTelescopeReducing ci.type fun args type => do
      let some (_, lhs, _) := type.eq? | throwError "unexpected guarded equation type"
      for arg in args do
        if ← Lean.Meta.isProp (← Lean.Meta.inferType arg) then
          if !(lhs.find? (· == arg)).isSome then return true
      return false
    hasExtraHypothesis := hasExtraHypothesis || extra
  unless hasExtraHypothesis do throwError "guarded fixture lost its extra equation hypothesis"

run_cmd liftTermElabM do
  for name in #[`ConLeche.SetTheory.dataPatternChanged, `ConLeche.SetTheory.dataPatternSkip] do
    let ci ← getConstInfo name
    let fn := mkConst name (ci.levelParams.map Level.param)
    Lean.Meta.forallTelescopeReducing (← Lean.Meta.inferType fn) fun args _ => do
      let projection ← withOptions (·.setBool `smartUnfolding false) do
        Lean.Meta.withTransparency .all (Lean.Meta.whnf (mkAppN fn args))
      unless (projection.find? fun e => e matches .proj _ _ _).isSome do
        throwError "negative fixture did not expose a projection: {name}: {projection}"
      -- Test rejection even with equation-compiler internals fully exposed.
      let rejected ← withOptions (·.setBool `smartUnfolding false) do
        return (← sourceNatProjectionView? projection).isNone
      unless rejected do throwError "unsupported projection candidate accepted: {name}"
      liftM (IO.println s!"-- REJECT source projection candidate: {name}")

run_cmd liftTermElabM do
  for name in #[`ConLeche.SetTheory.natIter, `ConLeche.SetTheory.dataPatternV,
      `ConLeche.SetTheory.dataPatternUnused] do
    let ci ← getConstInfo name
    let fn := mkConst name (ci.levelParams.map Level.param)
    Lean.Meta.forallTelescopeReducing (← Lean.Meta.inferType fn) fun args _ => do
      let call := mkAppN fn args
      let projection ← withOptions (·.setBool `smartUnfolding false) do
        Lean.Meta.withTransparency .all (Lean.Meta.whnf call)
      unless projection matches .proj _ _ _ do
        throwError "fixture did not expose a source projection: {name}: {projection}"
      let .proj structureName _ major := projection | unreachable!
      let wrongComponent := Expr.proj structureName 1 major
      let _ ← Lean.Meta.inferType wrongComponent
      let invalid ← withOptions (·.setBool `smartUnfolding false) do
        return (← sourceNatProjectionView? wrongComponent).isNone
      unless invalid do throwError "wrong source projection component accepted: {name}"
      liftM (IO.println s!"-- REJECT wrong projection component: {name}")
      let some view ← sourceNatProjectionView? projection | do
        let mut details := m!""
        for smart in [true,false] do
          let detail ← Lean.Meta.withNewMCtxDepth do
            withOptions (·.setBool `smartUnfolding smart) do
              let constant ← Lean.Meta.mkConstWithFreshMVarLevels name
              let (parameters,_,_) ← Lean.Meta.forallMetaTelescope (← Lean.Meta.inferType constant)
              let candidate := mkAppN constant parameters
              let same ← Lean.Meta.isDefEq candidate projection
              let candidate ← instantiateMVars candidate
              return m!"\nsmartUnfolding={smart}: defeq={same}, unresolved={candidate.hasMVar}, candidate={candidate}"
          details := details ++ detail
        let alternative ← withOptions (·.setBool `smartUnfolding false) do
          sourceNatProjectionView? projection
        if let some checked := alternative then
          unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType checked.equality)
              (← Lean.Meta.mkEq projection checked.value) do
            throwError "alternative projection equality has the wrong type"
          Lean.Meta.checkWithKernel (← Lean.Meta.mkLambdaFVars args checked.equality)
          details := details ++ m!"\nsmartUnfolding=false: production helper equality kernel-checked"
        throwError "missing production projection view for {name}: {projection}{details}\nExpr: {reprStr projection}"
      unless view.value.isAppOf ``Nat.rec do throwError "projection view is not primitive recursion: {name}"
      if view.value.hasMVar || view.equality.hasMVar then throwError "unresolved projection view: {name}"
      unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType view.equality)
          (← Lean.Meta.mkEq projection view.value) do
        throwError "incorrect projection/view equality: {name}"
      Lean.Meta.checkWithKernel (← Lean.Meta.mkLambdaFVars args view.equality)
      liftM (IO.println s!"-- Source checked projection view: {name}")

run_cmd do
  let natIterEquations ← liftTermElabM do
    let some equations ← Lean.Meta.getEqnsFor? `ConLeche.SetTheory.natIter |
      throwError "missing actual natIter equation metadata"
    unless equations.size == 2 do throwError "unexpected natIter equation count: {equations.size}"
    return equations
  let env ← getEnv
  let (boot,_) ← liftIO (emitNatBootstrap env)
  let roots := #[`ConLeche.SetTheory.dataRecV_zero, `ConLeche.SetTheory.dataRecV_step,
    `ConLeche.SetTheory.dataRecV_mem, `ConLeche.SetTheory.dataRecV_congr,
    `ConLeche.SetTheory.dataRecNat_zero, `ConLeche.SetTheory.dataRecNat_step,
    `ConLeche.SetTheory.dataRecNested_zero, `ConLeche.SetTheory.dataRecNested_step,
    `ConLeche.SetTheory.dataRecNested_mem, `ConLeche.SetTheory.dataRecFun_zero,
    `ConLeche.SetTheory.dataRecFun_mem, `ConLeche.SetTheory.dataRecFun_step,
    `ConLeche.SetTheory.dataRecNat_range, `ConLeche.SetTheory.dataRecNatIndex_range,
    `ConLeche.SetTheory.dataRecNatIndex_step, `ConLeche.SetTheory.dataRecNatNested_range,
    `ConLeche.SetTheory.dataRecNat_as_index, `ConLeche.SetTheory.dataRecNatFun_zero_range,
    `ConLeche.SetTheory.dataRecNatFun_range,
    `ConLeche.SetTheory.dataPatternV_zero, `ConLeche.SetTheory.dataPatternV_step,
    `ConLeche.SetTheory.dataPatternNat_zero, `ConLeche.SetTheory.dataPatternNat_step,
    `ConLeche.SetTheory.dataPatternNat_range, `ConLeche.SetTheory.dataAdd_step,
    `ConLeche.SetTheory.dataPatternBool_zero, `ConLeche.SetTheory.dataPatternBool_step,
    `ConLeche.SetTheory.dataPatternBool_range, `ConLeche.SetTheory.dataPatternBool_as_argument,
    `ConLeche.SetTheory.dataRecFinite_zero, `ConLeche.SetTheory.dataRecFinite_step,
    `ConLeche.SetTheory.dataRecFinite_range, `ConLeche.SetTheory.dataRecFinite_nested,
    `ConLeche.SetTheory.dataRecFinite_as_argument, `ConLeche.SetTheory.dataRecFinite_as_index,
    `ConLeche.SetTheory.dataRecFinite_contract,
    `ConLeche.SetTheory.dataCaseFinite_zero, `ConLeche.SetTheory.dataCaseFinite_step,
    `ConLeche.SetTheory.dataCaseFinite_range] ++ natIterEquations
  let schemaRoots := #[`ConLeche.SetTheory.dataSchema_compound_mem,
    `ConLeche.SetTheory.dataSchema_compound_congr]
  let finiteAuxRoots := #[`ConLeche.SetTheory.dataFiniteSchema_range]
  let finiteObservationRoots := #[`ConLeche.SetTheory.dataRecWitness_field]
  let concreteRoots := #[`ConLeche.SetTheory.dataSchema_concrete_call]
  let choiceRoots := #[`ConLeche.SetTheory.dataChoiceNat_spec,
    `ConLeche.SetTheory.dataChoiceNat_apply, `ConLeche.SetTheory.dataChoiceNat_repack,
    `ConLeche.SetTheory.dataChoiceNat_succ, `ConLeche.SetTheory.dataChoiceNat_range]
  let orderRoots := #[`ConLeche.SetTheory.dataOrderTri,
    `ConLeche.SetTheory.dataOrderTriChosen, `ConLeche.SetTheory.dataOrderTriRec,
    `ConLeche.SetTheory.dataOrderSuccLess, `ConLeche.SetTheory.dataOrderSuccLe,
    `ConLeche.SetTheory.dataOrderSuccNonzero, `ConLeche.SetTheory.dataOrderZeroLe,
    `ConLeche.SetTheory.dataOrderPredecessor, `ConLeche.SetTheory.dataOrderMaxLeft,
    `ConLeche.SetTheory.dataOrderMaxRight]
  let sourceRoots := #[`ConLeche.SetTheory.vnat_inj, `ConLeche.SetTheory.natrec_vnat,
    `ConLeche.SetTheory.natrec_empty, `ConLeche.SetTheory.vnat_mem_omega,
    `ConLeche.SetTheory.mem_omega_iff, `ConLeche.SetTheory.natrec_mem_vsucc,
    `ConLeche.SetTheory.pt_not_mem_omega, `ConLeche.SetTheory.unitSetAt_mem_univ]
  let typingRoots := #[`ConLeche.SetTheory.dataSchemaNat_var, `ConLeche.SetTheory.dataSchemaNat_compound,
    `ConLeche.SetTheory.dataSchemaNat_nested, `ConLeche.SetTheory.dataSchemaNat_concrete,
    `ConLeche.SetTheory.dataSchemaNat_captured, `ConLeche.SetTheory.dataSchemaVNat_compound,
    `ConLeche.SetTheory.dataSchemaPropNat, `ConLeche.SetTheory.dataSchemaNat_forward,
    `ConLeche.SetTheory.dataSchemaNat_recArgument, `ConLeche.SetTheory.dataSchemaPropNat_concrete,
    `ConLeche.SetTheory.dataSchemaPropNat_choice, `ConLeche.SetTheory.dataSchemaFiniteDomainUnused]
  let proofEqualityRoots := #[`ConLeche.SetTheory.dataProofHEq,
    `ConLeche.SetTheory.dataProofHEqRefl, `ConLeche.SetTheory.dataProofHEqContext,
    `ConLeche.SetTheory.dataProofHEqInduction, `ConLeche.SetTheory.dataProofHEqDifferentProps,
    `ConLeche.SetTheory.dataProofHEqDistinct, `ConLeche.SetTheory.dataProofHEqTransport,
    `ConLeche.SetTheory.dataProofHEqDistinctInduction]
  let (_,plan) := ((roots ++ schemaRoots ++ finiteAuxRoots ++ finiteObservationRoots ++ concreteRoots ++ choiceRoots ++ orderRoots ++ sourceRoots ++ typingRoots ++ proofEqualityRoots).forM (scheduleProof env)).run boot
  for n in plan.order.extract boot.order.size plan.order.size do
    match ← liftIO (runThm env n) with
    | .error message => throwError "data-rec fixture {n}: {message}"
    | .ok text =>
      for d in ← liftIO takePendingDefs do liftIO (IO.println d)
      liftIO (IO.println text)
      liftIO (IO.println s!"-- OK {n}")
  -- Statically known zero/successor iota computations may now disappear;
  -- every fixture is still emitted and checked above. Unknown-index uses
  -- continue to require the production recurrence representation.
  let staticIotaRoots := #[`ConLeche.SetTheory.dataRecV_zero,
    `ConLeche.SetTheory.dataRecNat_zero, `ConLeche.SetTheory.dataRecNested_zero,
    `ConLeche.SetTheory.dataRecFun_zero, `ConLeche.SetTheory.dataRecNatFun_zero_range,
    `ConLeche.SetTheory.dataRecNatIndex_step, `ConLeche.SetTheory.dataPatternV_zero,
    `ConLeche.SetTheory.dataPatternNat_zero, `ConLeche.SetTheory.natIter.eq_1,
    `ConLeche.SetTheory.dataPatternBool_zero, `ConLeche.SetTheory.dataRecFinite_zero,
    `ConLeche.SetTheory.dataCaseFinite_zero, `ConLeche.SetTheory.dataCaseFinite_step]
  for n in roots.filter (!staticIotaRoots.contains ·) do
    let schema ← liftTermElabM (lowerSchema n)
    unless (schema.splitOn "nrc").length > 1 do
      throwError "production fixture bypassed nrc: {n}"
  for n in schemaRoots do
    let schema ← liftTermElabM (lowerSchema n)
    unless (schema.splitOn "sbsc").length > 1 do
      throwError "production fixture bypassed sbsc: {n}"
  -- This conclusion is only P: the runtime iteration must occur in its proof,
  -- where its carrier membership is needed to extract the proof field.
  for n in finiteObservationRoots do
    match ← liftIO (runThm env n) with
    | .error message => throwError "finite iteration observation failed: {n}: {message}"
    | .ok text =>
      unless (text.splitOn "(nrc ").length > 1 do
        throwError "finite proof-field observation bypassed the represented iteration: {n}"
  liftTermElabM do
    let ci ← getConstInfo `ConLeche.SetTheory.dataChoiceNat_spec
    Lean.Meta.forallTelescope ci.type fun xs _ => do
      let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
        let selected ← Lean.Meta.mkAppM ``Classical.choose #[xs[3]!]
        let C ← lC selected
        let .app "gch" [.app "ab" [.var n,.app "an" [guard,_]]] := C |
          throwError "Nat choice lost its actual guarded gch value: {C}"
        unless guard == naturalGuard (cv n) do throwError "Nat choice lost its witness domain"
        let untyped ← try
            let _ ← natPf C
            pure false
          catch ex => pure (decide (((← ex.toMessageData.toString).splitOn "no recorded guard").length > 1))
        unless untyped do throwError "M-only typing invented naturalness for arbitrary gch"
        let typed ← natExprPf selected
        unless typed.stmt == naturalGuard C do throwError "selected Nat guard mismatch"
        let noExistenceProof ← withReader (fun c => { c with hyps := #[] }) do
          try
            let _ ← natExprPf selected
            pure false
          catch ex => pure (decide (((← ex.toMessageData.toString).splitOn "unknown hypothesis").length > 1))
        unless noExistenceProof do throwError "Nat choice acquired typing without its existential proof"
      (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[] }).run' 0
  liftIO (IO.println "-- Source Omega/Natrec and pt_not_mem_omega: complete reachable dependency prefix emitted")
  liftIO (IO.println "-- Source conditional induction: unitSetAt_mem_univ base and successor conversions checked")
  liftTermElabM do
    let ci ← getConstInfo `ConLeche.SetTheory.dataSchemaNat_var
    Lean.Meta.forallTelescope ci.type fun xs _ => do
      let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
        let ctx ← read
        let some (F,some y) := ctx.schemas.lookup xs[2]!.fvarId! |
          throwError "missing source function schema"
        let expected := wal y (wi (naturalGuard (cv y)) (naturalGuard (.var F)))
        unless ctx.schemaContracts.lookup F == some expected do
          throwError "Nat function lost its actual source-type contract"
        unless (← schemaTypingContract xs[2]! F y) == some expected do
          throwError "production source typing contract changed"
        unless (← sourceTypeGuard xs[0]! (cv "probe")) == none &&
            (← sourceTypeGuard (mkConst ``Nat) (cv "probe")) == some (naturalGuard (cv "probe")) &&
            (← sourceTypeGuard (.sort .zero) (cv "probe")) == some (← propGuard (cv "probe")) do
          throwError "represented source type guards changed"
        let C ← lC (mkApp xs[2]! xs[3]!)
        for (label,fragment,context) in [
            ("missing contract metadata","no recorded source typing contract",{ctx with schemaContracts := []}),
            ("missing contract evidence","no typing-contract evidence",{ctx with hyps := ctx.hyps.filter (·.2 != expected)}),
            ("missing argument guard","no recorded guard",{ctx with hyps := ctx.hyps.filter (·.1 != xs[3]!.fvarId!)})] do
          let rejected ← withReader (fun _ => context) do
            try
              let _ ← natPf C
              pure false
            catch ex => pure (decide (((← ex.toMessageData.toString).splitOn fragment).length > 1))
          unless rejected do throwError "source schema typing accepted {label}"
      (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[] }).run' 0
  liftIO (IO.println "-- Source schema contracts: V/Nat/Prop guards checked; missing contract/evidence/domain guard rejected")
  liftTermElabM do
    let ci ← getConstInfo `ConLeche.SetTheory.dataRecFinite_range
    forallTelescope ci.type fun xs _ => do
      let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
        let call := mkAppN (mkConst `ConLeche.SetTheory.dataRecFinite) (xs.extract 2 5)
        let result ← sourceGuardPf call
        let some expected ← sourceTypeGuard (← inferType call) (← lC call) | throwError "missing finite iteration result guard"
        unless result.stmt == expected do throwError "finite iteration lost its actual result carrier"
        let ctx ← read
        for (label,fragment,context) in [
            ("missing step range metadata","no recorded source typing contract",{ctx with schemaContracts := []}),
            ("missing step range evidence","no typing-contract evidence",{ctx with hyps := ctx.hyps.filter (·.1 != xs[2]!.fvarId!)}),
            ("missing seed carrier membership","no recorded carrier guard",{ctx with hyps := ctx.hyps.filter (·.1 != xs[3]!.fvarId!)}),
            ("missing natural index membership","no recorded guard",{ctx with hyps := ctx.hyps.filter (·.1 != xs[4]!.fvarId!)})] do
          let rejection ← withReader (fun _ => context) do
            try
              let _ ← sourceGuardPf call
              pure none
            catch ex => pure (some (← ex.toMessageData.toString))
          let some message := rejection | throwError "finite iteration accepted {label}"
          unless (message.splitOn fragment).length > 1 do
            throwError "unexpected finite iteration typing rejection for {label}: {message}"
      (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
  liftIO (IO.println "-- Source finite iteration typing: seed/index membership and step range contract/evidence required")
  liftTermElabM do
    let ci ← getConstInfo `ConLeche.SetTheory.dataProofHEqDistinct
    Lean.Meta.forallTelescope ci.type fun xs _ => do
      let contextCheck : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun binders => do
        let left ← lP xs[2]!
        let right ← lP xs[3]!
        let ctx ← read
        unless ctx.hyps.any (fun entry => entry.1 == xs[4]!.fvarId! && entry.2 == left) &&
            ctx.hyps.any (fun entry => entry.1 == xs[5]!.fvarId! && entry.2 == right) do
          throwError "proof HEq lost one of its actual proposition assumptions"
        let result := (wrapBinders binders wtru "").1
        unless result == wi left (wi right wtru) do
          throwError "proof HEq declaration lost a source proof premise: {result}"
      (contextCheck { V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[] }).run' 0
      withLocalDeclD `other (← inferType xs[1]!) fun other => do
        withLocalDeclD `a xs[0]! fun a => do
          let foreign ← mkAppOptM `ConLeche.SetTheory.Mem
            #[some xs[0]!,some other,some a,some a]
          let noneValue := mkApp (mkConst ``Option.none [.zero]) (mkConst ``Nat)
          let unsupported ← mkEq noneValue noneValue
          withLocalDeclD `foreignCarrier (← inferType xs[0]!) fun carrier => do
            withLocalDeclD `foreignValue carrier fun value => do
              let foreignData ← mkEq value value
              for (label,proposition,fragment) in [("unsupported proposition",unsupported,"unsupported"),
                  ("foreign-instance proposition",foreign,"unsupported source SetTheory instance"),
                  ("foreign-data proposition",foreignData,"equality at an unsupported type")] do
                withLocalDeclD `unrepresentedProof proposition fun q => do
                  for reverse in [false,true] do
                    let p := mkConst ``True.intro
                    let source ← if reverse then mkAppM ``proof_irrel_heq #[q,p]
                      else mkAppM ``proof_irrel_heq #[p,q]
                    let go : PM Unit := do
                      let rejected ← try
                          let _ ← lPf source
                          pure false
                        catch ex => pure (decide (((← ex.toMessageData.toString).splitOn fragment).length > 1))
                      unless rejected do throwError "proof HEq bypassed validation of {label}; reverse={reverse}"
                    (go {
                      V := xs[0]!,setTheory := some xs[1]!,sets := [(a.fvarId!,"a")],
                      cache := ← IO.mkRef {},aux := ← IO.mkRef #[] }).run' 0
  liftIO (IO.println "-- Proof HEq: both typed premises retained; unsupported/foreign-data/foreign-instance propositions rejected in both orders")
  for name in #[`ConLeche.SetTheory.dataHEqNatRejected,
      `ConLeche.SetTheory.dataHEqDifferentDataRejected] do
    match ← liftIO (runThm env name) with
    | .ok _ => throwError "HEq proof-only normalization crossed its supported proposition boundary: {name}"
    | .error message =>
      unless (message.splitOn "unsupported heterogeneous data equality").length > 1 do
        throwError "unexpected HEq rejection for {name}: {message}"
      liftIO (IO.println s!"-- REJECT unsupported HEq types: {name}")
  for name in #[`ConLeche.SetTheory.dataSchemaDependentBad] do
    match ← liftIO (runThm env name) with
    | .ok _ => throwError "unsupported schema type accepted: {name}"
    | .error message =>
      unless (message.splitOn "unsupported source type").length > 1 ||
          (message.splitOn "dependent function schema").length > 1 do
        throwError "unexpected schema type rejection: {message}"
      liftIO (IO.println s!"-- REJECT unsupported schema type: {name}")
  liftIO (IO.println "-- Source finite-result Nat recursion: Bool and independent enum computation, range, nested iteration, and concrete schema contracts checked")
