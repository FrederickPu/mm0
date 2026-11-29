import Lower.Main

/-!
# Regression boundary: Bool data must not become formula schemas

Until con-leche's deep inductive representation is implemented, reject both
used and unused Boolean data, internal binders, equality, and eliminators.
The supported direct-Prop path must remain available.
-/

namespace LowerBoundary

open ConLeche

abbrev BoolAlias := Bool

theorem used {V : Type} [SetTheory V] (b : Bool) : b = b := rfl
theorem unused {V : Type} [SetTheory V] (_b : Bool) (a : V) : a = a := rfl
theorem alias {V : Type} [SetTheory V] (b : BoolAlias) : b = b := rfl
theorem universal {V : Type} [SetTheory V] : True ∧ (∀ _b : Bool, True) :=
  ⟨True.intro, fun _ => True.intro⟩
theorem existential {V : Type} [SetTheory V] : ∃ b : Bool, b = true := ⟨true, rfl⟩
theorem recursion {V : Type} [SetTheory V] : True :=
  Bool.rec (motive := fun _ => True) True.intro True.intro false
theorem decision {V : Type} [SetTheory V] : decide True = true :=
  decide_true inferInstance
theorem closedEquality {V : Type} [SetTheory V] : (true = true) = True := eq_self true
theorem predicate {V : Type} [SetTheory V] (_F : Bool → Prop) : True := True.intro

theorem propTransport {V : Type} [SetTheory V] (P Q : Prop)
    (h : P = Q) (hp : P) : Q := @Eq.ndrec Prop P (fun R => R) hp Q h

end LowerBoundary

open Lean Elab Command Lower

run_cmd do
  let env ← getEnv
  let rejected := #[`LowerBoundary.used, `LowerBoundary.unused, `LowerBoundary.alias,
    `LowerBoundary.universal, `LowerBoundary.existential, `LowerBoundary.recursion,
    `LowerBoundary.decision, `LowerBoundary.closedEquality, `LowerBoundary.predicate]
  for n in rejected do
    match ← liftIO (runThm env n) with
    | .ok _ => throwError "Bool boundary regression: emitted a theorem for {n}"
    | .error message =>
      unless (message.splitOn "unsupported").length > 1 &&
          (message.splitOn "Bool").length > 1 do
        throwError "unexpected rejection for {n}: {message}"
  for n in #[`LowerBoundary.used, `LowerBoundary.unused, `LowerBoundary.alias,
      `LowerBoundary.universal, `LowerBoundary.existential, `LowerBoundary.decision,
      `LowerBoundary.closedEquality, `LowerBoundary.predicate] do
    let result ← liftTermElabM do
      try return Except.ok (← lowerSchema n)
      catch ex => return Except.error (← ex.toMessageData.toString)
    match result with
    | .ok _ => throwError "Bool boundary regression: emitted a formula schema for {n}"
    | .error _ => pure ()
  match ← liftIO (runThm env `LowerBoundary.propTransport) with
  | .error message => throwError "direct Prop transport regressed: {message}"
  | .ok _ => pure ()
  liftIO (IO.println s!"Bool boundary: {rejected.size} rejected; direct Prop transport supported")
