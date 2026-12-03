import Compiler.Main

/-!
# Regression boundary: unrepresented data must not become formula schemas

Check the same generic representation boundary for built-in and user-defined
ordinary types, aliases, unused binders, function schemas, and eliminators.
The supported direct-Prop paths remain available.
-/

namespace LowerBoundary

open ConLeche

abbrev OptionAlias := Option Nat
theorem optionUsed {V : Type} [SetTheory V] (o : Option Nat) : o = o := rfl
theorem optionUnused {V : Type} [SetTheory V] (_o : Option Nat) : True := True.intro
theorem optionAlias {V : Type} [SetTheory V] (o : OptionAlias) : o = o := rfl
theorem optionUniversal {V : Type} [SetTheory V] : True ∧ (∀ _o : Option Nat, True) :=
  ⟨True.intro,fun _ => True.intro⟩
theorem listUsed {V : Type} [SetTheory V] (xs : List Nat) : xs = xs := rfl
theorem listUnused {V : Type} [SetTheory V] (_xs : List Nat) : True := True.intro
theorem listExistential {V : Type} [SetTheory V] : ∃ xs : List Nat, xs = [] := ⟨[],rfl⟩
theorem optionDomainToAmbient {V : Type} [SetTheory V] (_F : Option Nat → V) : True := True.intro
theorem listDomainToAmbient {V : Type} [SetTheory V] (_F : List Nat → V) : True := True.intro
theorem optionRange {V : Type} [SetTheory V] (_F : V → Option Nat) : True := True.intro
theorem listRange {V : Type} [SetTheory V] (_F : Nat → List Nat) : True := True.intro

-- The former plain-enum/Bool fixtures and known closed eliminations are now
-- checked positives in FiniteDataBoundary. These remain outside the reflected
-- nonrecursive/nonindexed proof-only field fragment.
inductive Recursive where
  | stop
  | again (previous : Recursive)
inductive Indexed : Nat → Type where
  | zero : Indexed 0
inductive StoredProposition : Type where
  | pack (proposition : Prop)
inductive StoredData (α : Type) : Type where
  | pack (value : α)
inductive DependentProof (P : Prop) : Type where
  | pack (first : P) (second : HEq first first)

theorem recursiveData {V : Type} [SetTheory V] (_x : Recursive) : True := True.intro
theorem indexedData {V : Type} [SetTheory V] (_x : Indexed 0) : True := True.intro
theorem storedPropData {V : Type} [SetTheory V] (_x : StoredProposition) : True := True.intro
theorem storedFiniteData {V : Type} [SetTheory V] (_x : StoredData Bool) : True := True.intro
theorem dependentProofData {V : Type} [SetTheory V] (P : Prop) (_x : DependentProof P) : True := True.intro

-- Lean 4.36's Decidable is a structure with a Bool data field and a dependent
-- Reflects certificate, rather than an independent-proof-only sum. Closed
-- decide True computation remains a positive in FiniteDataBoundary.
theorem decisionCases {V : Type} [SetTheory V] (P : Prop) (d : Decidable P) : P ∨ ¬P := by
  cases d with
  | isTrue proof => exact Or.inl proof
  | isFalse proof => exact Or.inr proof
theorem decisionValue {V : Type} [SetTheory V] (P : Prop) (d : Decidable P) :
    @decide P d = true ↔ P := @decide_eq_true_iff P d

theorem propTransport {V : Type} [SetTheory V] (P Q : Prop)
    (h : P = Q) (hp : P) : Q := @Eq.ndrec Prop P (fun R => R) hp Q h

theorem propQuantified {V : Type} [SetTheory V] : True ∧ (∀ P : Prop, P → P) :=
  ⟨True.intro,fun _ hp => hp⟩

end LowerBoundary

open Lean Elab Command Compiler

run_cmd do
  let env ← getEnv
  let rejected := #[`LowerBoundary.optionUsed, `LowerBoundary.optionUnused,
    `LowerBoundary.optionAlias, `LowerBoundary.optionUniversal,
    `LowerBoundary.listUsed, `LowerBoundary.listUnused, `LowerBoundary.listExistential,
    `LowerBoundary.optionDomainToAmbient, `LowerBoundary.listDomainToAmbient,
    `LowerBoundary.optionRange, `LowerBoundary.listRange, `LowerBoundary.recursiveData,
    `LowerBoundary.indexedData, `LowerBoundary.storedPropData, `LowerBoundary.storedFiniteData,
    `LowerBoundary.dependentProofData, `LowerBoundary.decisionCases, `LowerBoundary.decisionValue]
  for n in rejected do
    match ← liftIO (runThm env n) with
    | .ok _ => throwError "unsupported-data boundary regression: emitted a theorem for {n}"
    | .error message =>
      unless (message.splitOn "unsupported").length > 1 do
        throwError "unexpected rejection for {n}: {message}"
  for n in rejected do
    let result ← liftTermElabM do
      try return Except.ok (← lowerSchema n)
      catch ex => return Except.error (← ex.toMessageData.toString)
    match result with
    | .ok _ => throwError "unsupported-data boundary regression: emitted a formula schema for {n}"
    | .error message =>
      unless (message.splitOn "unsupported").length > 1 do
        throwError "unexpected schema rejection for {n}: {message}"
  for n in #[`LowerBoundary.propTransport, `LowerBoundary.propQuantified] do
    match ← liftIO (runThm env n) with
    | .error message => throwError "direct Prop regressed: {n}: {message}"
    | .ok _ => pure ()
  liftIO (IO.println s!"Unsupported-data boundary: {rejected.size} rejected; direct Prop transport and quantification supported")
