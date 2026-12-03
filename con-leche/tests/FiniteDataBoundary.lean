import Compiler.Main

/-! Checked constant-functor data fixtures. Runtime values use the production
source tower/sum carrier and lamV/application interpretation. -/

namespace ConLeche.SetTheory.FiniteBoundary

inductive Shade where
  | light
  | dark

inductive Three where
  | first
  | second
  | third

inductive Single where
  | unit

inductive Vacant

inductive ProofBox (P : Prop) : Type where
  | pack (proof : P)

inductive ProofChoice (P : Prop) : Type where
  | absent
  | present (proof : P)

inductive BothProofs (P Q : Prop) : Type where
  | pack (left : P) (right : Q)

inductive Phantom (α : Type) where
  | left
  | right

abbrev BoolAlias := Bool
abbrev ShadeAlias := Shade

theorem used {V : Type} [SetTheory V] (b : Bool) : b = b := rfl
theorem unused {V : Type} [SetTheory V] (_b : Bool) (a : V) : a = a := rfl
theorem alias {V : Type} [SetTheory V] (b : BoolAlias) : b = b := rfl
theorem universal {V : Type} [SetTheory V] : True ∧ (∀ _b : Bool, True) :=
  ⟨True.intro,fun _ => True.intro⟩
theorem existential {V : Type} [SetTheory V] : ∃ b : Bool, b = true := ⟨true,rfl⟩
theorem recursion {V : Type} [SetTheory V] : True :=
  Bool.rec (motive := fun _ => True) True.intro True.intro false
theorem decision {V : Type} [SetTheory V] : decide True = true := decide_true inferInstance
theorem closedEquality {V : Type} [SetTheory V] : (true = true) = True := eq_self true
theorem predicate {V : Type} [SetTheory V] (_F : Bool → Prop) : True := True.intro

theorem enumUsed {V : Type} [SetTheory V] (s : Shade) : s = s := rfl
theorem enumUnused {V : Type} [SetTheory V] (_s : Shade) (a : V) : a = a := rfl
theorem enumAlias {V : Type} [SetTheory V] (s : ShadeAlias) : s = s := rfl
theorem enumUniversal {V : Type} [SetTheory V] : True ∧ (∀ _s : Shade, True) :=
  ⟨True.intro,fun _ => True.intro⟩
theorem enumExistential {V : Type} [SetTheory V] : ∃ s : Shade, s = Shade.light := ⟨_,rfl⟩
theorem enumRecursion {V : Type} [SetTheory V] : True :=
  Shade.rec (motive := fun _ => True) True.intro True.intro Shade.light
theorem enumPredicate {V : Type} [SetTheory V] (_F : Shade → Prop) : True := True.intro
theorem enumDomainToAmbient {V : Type} [SetTheory V] (_F : Shade → V) : True := True.intro
theorem boolDomainToAmbient {V : Type} [SetTheory V] (_F : Bool → V) : True := True.intro
theorem boolRange {V : Type} [SetTheory V] (_F : V → Bool) : True := True.intro
theorem enumRange {V : Type} [SetTheory V] (_F : Nat → Shade) : True := True.intro
theorem proofValueEquality {V : Type} [SetTheory V] (p q : true = true) : HEq p q :=
  proof_irrel_heq p q
theorem finiteSchemaRange {V : Type} [SetTheory V] (f : Bool → Nat) (b : Bool) :
    f b = 0 ∨ 0 < f b := Nat.eq_zero_or_pos _
theorem enumRangeApply {V : Type} [SetTheory V] (f : V → Shade) (a : V)
    (all : ∀ s : Shade, s = s) : f a = f a := all _
theorem enumRangeCases {V : Type} [SetTheory V] (f : V → Shade) (a : V) : True := by
  cases f a <;> exact True.intro
theorem enumSchemaNested {V : Type} [SetTheory V] (f : Shade → Nat) (g : V → Shade) (a : V) :
    f (g a) = 0 ∨ 0 < f (g a) := Nat.eq_zero_or_pos _
theorem enumRangeExists {V : Type} [SetTheory V] (f : V → Shade) (a : V) :
    ∃ s : Shade, s = f a := ⟨f a,rfl⟩
theorem enumRangeProofField {V : Type} [SetTheory V] (P Q : Prop) (f : V → BothProofs P Q) (a : V) : Q := by
  cases f a with | pack _p q => exact q

-- Known source computations disappear generically even when the runtime data
-- family has fields outside this fragment.
theorem optionRecursion {V : Type} [SetTheory V] : True :=
  Option.rec (motive := fun _ => True) True.intro (fun _ => True.intro) (none : Option Nat)
theorem listRecursion {V : Type} [SetTheory V] : True :=
  List.rec (motive := fun _ => True) True.intro (fun _ _ _ => True.intro) ([] : List Nat)

theorem applyFinite {V : Type} [SetTheory V] (b : Bool) (all : ∀ x : Bool, x = x) : b = b := all b
theorem applyCtor {V : Type} [SetTheory V] (all : ∀ x : Three, x = x) : Three.third = Three.third := all _
theorem finiteCongr {V : Type} [SetTheory V] (P : Three → Prop) (a b : Three) (h : a = b) :
    P a ↔ P b := by cases h; exact Iff.rfl
theorem finiteForallCongr {V : Type} [SetTheory V] (P Q : Shade → Prop)
    (h : ∀ s, P s ↔ Q s) : (∀ s, P s) = ∀ s, Q s := forall_congr (fun s => propext (h s))
theorem singleUsed {V : Type} [SetTheory V] (x : Single) : x = x := rfl
theorem singleExists {V : Type} [SetTheory V] : ∃ x : Single, x = Single.unit := ⟨_,rfl⟩
theorem phantomParameter {V : Type} [SetTheory V] (x : Phantom Nat) : x = x := rfl
theorem proofCtor {V : Type} [SetTheory V] (P : Prop) (p : P) (all : ∀ x : ProofBox P, x = x) :
    ProofBox.pack p = ProofBox.pack p := all _
theorem proofExists {V : Type} [SetTheory V] (P : Prop) (p : P) : ∃ _x : ProofBox P, P := ⟨.pack p,p⟩
theorem proofExistsElim {V : Type} [SetTheory V] (P : Prop) (h : ∃ x : ProofBox P, x = x) : True :=
  Exists.elim h (fun _ _ => True.intro)
theorem runtimeCases {V : Type} [SetTheory V] (s : Three) : True := by cases s <;> exact True.intro
theorem proofCases {V : Type} [SetTheory V] (P : Prop) (x : ProofBox P) : P := by cases x with | pack p => exact p
theorem secondProof {V : Type} [SetTheory V] (P Q : Prop) (x : BothProofs P Q) : Q := by
  cases x with | pack _p q => exact q
theorem bothProofCtor {V : Type} [SetTheory V] (P Q : Prop) (p : P) (q : Q)
    (all : ∀ x : BothProofs P Q, x = x) : BothProofs.pack p q = BothProofs.pack p q := all _
theorem emptyCases {V : Type} [SetTheory V] (x : Vacant) : False := by cases x

noncomputable def enumSelect {V : Type} [SetTheory V] (s : Shade) (a b : V) : V :=
  Shade.rec (motive := fun _ => V) a b s
theorem enumSelect_mem {V : Type} [SetTheory V] (s : Shade) (a b : V) :
    enumSelect s a b ∈ˢ upair a b := by
  cases s
  · exact mem_upair_left _ _
  · exact mem_upair_right _ _
noncomputable def boolSelect {V : Type} [SetTheory V] (s : Bool) (a b : V) : V :=
  Bool.rec (motive := fun _ => V) a b s
theorem boolSelect_mem {V : Type} [SetTheory V] (s : Bool) (a b : V) :
    boolSelect s a b ∈ˢ upair a b := by
  cases s
  · exact mem_upair_left _ _
  · exact mem_upair_right _ _
noncomputable def threeSelect {V : Type} [SetTheory V] (s : Three) (a b c : V) : V :=
  Three.rec (motive := fun _ => V) a b c s
theorem threeSelect_mem {V : Type} [SetTheory V] (s : Three) (a b c : V) :
    threeSelect s a b c ∈ˢ binUnion (upair a b) (sing c) := by
  cases s
  · exact mem_binUnion.mpr (Or.inl (mem_upair_left _ _))
  · exact mem_binUnion.mpr (Or.inl (mem_upair_right _ _))
  · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
noncomputable def proofSelect {V : Type} [SetTheory V] (P : Prop) (s : ProofChoice P) (a b : V) : V :=
  ProofChoice.rec (motive := fun _ => V) a (fun _ => b) s
theorem proofSelect_mem {V : Type} [SetTheory V] (P : Prop) (s : ProofChoice P) (a b : V) :
    proofSelect P s a b ∈ˢ upair a b := by
  cases s
  · exact mem_upair_left _ _
  · exact mem_upair_right _ _

def enumFib {V : Type} [SetTheory V] : Shade → V → Prop
  | .light, X => Strict X
  | .dark, X => X ∈ˢ univZero
theorem enumFib_light {V : Type} [SetTheory V] (X : V) : enumFib Shade.light X ↔ Strict X := Iff.rfl
theorem enumFib_dark {V : Type} [SetTheory V] (X : V) : enumFib Shade.dark X ↔ X ∈ˢ univZero := Iff.rfl
theorem enumIsTy {V : Type} [SetTheory V] (s : Shade) (X : V) (h : enumFib s X) : IsTy X := by
  cases s
  · exact Or.inr h
  · exact Or.inl h

end ConLeche.SetTheory.FiniteBoundary

open Lean Meta Elab Command Compiler

run_cmd do
  let env ← getEnv
  let (boot,_) ← liftIO (emitNatBootstrap env)
  liftTermElabM do
    for name in #[`ConLeche.SetTheory.FiniteBoundary.boolSelect,
        `ConLeche.SetTheory.FiniteBoundary.enumSelect] do
      let info ← getConstInfo name
      forallTelescope info.type fun xs _ => do
        let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
          let some view ← finiteView? (← inferType xs[2]!) | throwError "missing generic finite view"
          checkWithKernel view.carrier.equality
          for constructor in view.constructors do checkWithKernel constructor.equality
          let carrier ← lC view.spec.type
          let _ ← eqv [] carrier (← lC view.carrier.lowering)
          let major ← lC xs[2]!
          unless major matches .app "cv" [.var _] do throwError "runtime finite data became a formula schema"
          let call := mkAppN (mkConst info.name (info.levelParams.map Level.param)) xs
          let value ← lC call
          let registry ← defRegistry.get
          let .app app [.app lam [_binder,domain,_body],actual] := value |
            throwError "runtime finite eliminator lost its source function application: {value}"
          unless (registry.byLean[`ConLeche.SetTheory.app]?).map (·.name) == some app &&
              (registry.byLean[`ConLeche.SetModel.lamV]?).map (·.name) == some lam && actual == major do
            throwError "runtime finite eliminator did not retain actual source lamV/app"
          let _ ← eqv [] domain carrier
          let sourceProof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
          let proofValue ← lC sourceProof
          let _ ← eqv [] proofValue (← sourceValue `ConLeche.SetTheory.pt #[])
        (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
    let info ← getConstInfo `ConLeche.SetTheory.FiniteBoundary.bothProofCtor
    forallTelescope info.type fun xs _ => do
      let go : PM Unit := introBinders (xs.extract 2 6).toList #[] fun _ => do
        let constructor ← mkAppM `ConLeche.SetTheory.FiniteBoundary.BothProofs.pack #[xs[4]!,xs[5]!]
        let _ ← finiteValueTypingPf constructor
        for missing in #[xs[4]!,xs[5]!] do
          let result : Except String Unit ← try
              withReader (fun ctx => {ctx with hyps := ctx.hyps.filter (·.1 != missing.fvarId!)}) do
                let _ ← finiteValueTypingPf constructor
                pure ()
              pure (.ok ())
            catch ex => pure (.error (← ex.toMessageData.toString))
          match result with
          | .ok _ => throwError "finite constructor typing discarded a required source proof field"
          | .error message =>
            unless (message.splitOn "unknown hypothesis").length > 1 do
              throwError "unexpected missing finite proof-field rejection: {message}"
      (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
    let info ← getConstInfo `ConLeche.SetTheory.FiniteBoundary.secondProof
    forallTelescope info.type fun xs _ => do
      let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
        let projection := Expr.proj `ConLeche.SetTheory.FiniteBoundary.BothProofs 1 xs[4]!
        checkWithKernel projection
        let some _ ← finiteProjectionProof? projection | throwError "missing finite proof-field projection view"
        let result : Except String Unit ← try
            withReader (fun ctx => {ctx with hyps := ctx.hyps.filter (·.1 != xs[4]!.fvarId!)}) do
              let _ ← finiteProjectionProof? projection
              pure ()
            pure (.ok ())
          catch ex => pure (.error (← ex.toMessageData.toString))
        match result with
        | .ok _ => throwError "finite proof-field projection discarded its carrier-membership premise"
        | .error message =>
          unless (message.splitOn "no recorded carrier guard").length > 1 do
            throwError "unexpected missing finite carrier-guard rejection: {message}"
      (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
    liftM (IO.println "-- Source finite views: kernel carrier/constructor certificates, data values, and runtime lamV/app checked for independent declarations")
    liftM (IO.println "-- Source finite proof fields: both constructor premises and projected-value carrier membership required")
    let info ← getConstInfo `ConLeche.SetTheory.FiniteBoundary.enumRangeApply
    forallTelescope info.type fun xs _ => do
      let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
        let value := mkApp xs[2]! xs[3]!
        let _ ← sourceGuardPf value
        for missingEvidence in #[false,true] do
          let result : Except String Unit ← try
              withReader (fun ctx => if missingEvidence then
                  {ctx with hyps := ctx.hyps.filter (·.1 != xs[2]!.fvarId!)}
                else {ctx with schemaContracts := []}) do
                let _ ← sourceGuardPf value
                pure ()
              pure (.ok ())
            catch ex => pure (.error (← ex.toMessageData.toString))
          let fragment := if missingEvidence then "no typing-contract evidence" else "no recorded source typing contract"
          match result with
          | .ok _ => throwError "finite schema result acquired typing without its range contract"
          | .error message =>
            unless (message.splitOn fragment).length > 1 do
              throwError "unexpected finite range-contract rejection: {message}"
      (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
    liftM (IO.println "-- Source finite schema ranges: contracts and their hypothesis evidence required")
  for definition in ← liftIO takePendingDefs do liftIO (IO.println definition)
  let roots := #[`ConLeche.SetModel.app_lamV, `ConLeche.SetTheory.Tower.inj_inj,
    `ConLeche.SetTheory.FiniteBoundary.used, `ConLeche.SetTheory.FiniteBoundary.unused,
    `ConLeche.SetTheory.FiniteBoundary.alias, `ConLeche.SetTheory.FiniteBoundary.universal,
    `ConLeche.SetTheory.FiniteBoundary.existential, `ConLeche.SetTheory.FiniteBoundary.recursion,
    `ConLeche.SetTheory.FiniteBoundary.decision, `ConLeche.SetTheory.FiniteBoundary.closedEquality,
    `ConLeche.SetTheory.FiniteBoundary.predicate, `ConLeche.SetTheory.FiniteBoundary.enumUsed,
    `ConLeche.SetTheory.FiniteBoundary.enumUnused, `ConLeche.SetTheory.FiniteBoundary.enumAlias,
    `ConLeche.SetTheory.FiniteBoundary.enumUniversal, `ConLeche.SetTheory.FiniteBoundary.enumExistential,
    `ConLeche.SetTheory.FiniteBoundary.enumRecursion, `ConLeche.SetTheory.FiniteBoundary.enumPredicate,
    `ConLeche.SetTheory.FiniteBoundary.enumDomainToAmbient, `ConLeche.SetTheory.FiniteBoundary.boolDomainToAmbient,
    `ConLeche.SetTheory.FiniteBoundary.boolRange, `ConLeche.SetTheory.FiniteBoundary.enumRange,
    `ConLeche.SetTheory.FiniteBoundary.proofValueEquality, `ConLeche.SetTheory.FiniteBoundary.finiteSchemaRange,
    `ConLeche.SetTheory.FiniteBoundary.enumRangeApply, `ConLeche.SetTheory.FiniteBoundary.enumRangeCases,
    `ConLeche.SetTheory.FiniteBoundary.enumSchemaNested, `ConLeche.SetTheory.FiniteBoundary.enumRangeExists,
    `ConLeche.SetTheory.FiniteBoundary.enumRangeProofField,
    `ConLeche.SetTheory.FiniteBoundary.optionRecursion, `ConLeche.SetTheory.FiniteBoundary.listRecursion,
    `ConLeche.SetTheory.FiniteBoundary.applyFinite, `ConLeche.SetTheory.FiniteBoundary.applyCtor,
    `ConLeche.SetTheory.FiniteBoundary.finiteCongr, `ConLeche.SetTheory.FiniteBoundary.finiteForallCongr,
    `ConLeche.SetTheory.FiniteBoundary.singleUsed,
    `ConLeche.SetTheory.FiniteBoundary.singleExists, `ConLeche.SetTheory.FiniteBoundary.phantomParameter,
    `ConLeche.SetTheory.FiniteBoundary.proofCtor, `ConLeche.SetTheory.FiniteBoundary.proofExists,
    `ConLeche.SetTheory.FiniteBoundary.proofExistsElim, `ConLeche.SetTheory.FiniteBoundary.runtimeCases,
    `ConLeche.SetTheory.FiniteBoundary.proofCases, `ConLeche.SetTheory.FiniteBoundary.emptyCases,
    `ConLeche.SetTheory.FiniteBoundary.secondProof, `ConLeche.SetTheory.FiniteBoundary.bothProofCtor,
    `ConLeche.SetTheory.FiniteBoundary.enumSelect_mem, `ConLeche.SetTheory.FiniteBoundary.boolSelect_mem,
    `ConLeche.SetTheory.FiniteBoundary.threeSelect_mem, `ConLeche.SetTheory.FiniteBoundary.proofSelect_mem,
    `ConLeche.SetTheory.FiniteBoundary.enumFib_light,
    `ConLeche.SetTheory.FiniteBoundary.enumFib_dark, `ConLeche.SetTheory.Fib_false,
    `ConLeche.SetTheory.Fib_true, `ConLeche.SetTheory.IsTy_of_Fib,
    `ConLeche.SetTheory.FiniteBoundary.enumIsTy]
  let (_,plan) := (roots.forM (scheduleProof env)).run boot
  let emitted ← liftIO (emitProofs env (plan.order.extract boot.order.size plan.order.size))
  unless emitted.successful do
    throwError "finite source fixtures failed; all scheduled roots were attempted (see lower diagnostics)"
  liftIO (IO.println s!"-- Source finite strict boundary: all {roots.size} roots and their scheduled dependencies emitted successfully")
