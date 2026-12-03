import Compiler.Main

/-! Source reflexivity may erase a proof detour, but does not introduce a
representation for an unsupported endpoint type or theorem parameter. -/

namespace ConLeche.SetTheory.ReflexivityBoundary

theorem transportV {V : Type} [SetTheory V] (a : V) : a = a :=
  Eq.ndrec (motive := fun _ : Decidable (0 = 0) => a = a) rfl
    (Subsingleton.elim (isTrue rfl) (Classical.propDecidable (0 = 0)))

theorem transportNat {V : Type} [SetTheory V] (n : Nat) : n = n :=
  Eq.ndrec (motive := fun _ : Decidable (0 = 0) => n = n) rfl
    (Subsingleton.elim (isTrue rfl) (Classical.propDecidable (0 = 0)))

theorem transportBool {V : Type} [SetTheory V] (b : Bool) : b = b :=
  Eq.ndrec (motive := fun _ : Decidable (0 = 0) => b = b) rfl
    (Subsingleton.elim (isTrue rfl) (Classical.propDecidable (0 = 0)))

theorem transportProp {V : Type} [SetTheory V] (P : Prop) : P = P :=
  Eq.ndrec (motive := fun _ : Decidable (0 = 0) => P = P) rfl
    (Subsingleton.elim (isTrue rfl) (Classical.propDecidable (0 = 0)))

theorem transportComputed {V : Type} [SetTheory V] (n : Nat) : n + 0 = n :=
  Eq.ndrec (motive := fun _ : Decidable (0 = 0) => n + 0 = n) rfl
    (Subsingleton.elim (isTrue rfl) (Classical.propDecidable (0 = 0)))

theorem transportNested {V : Type} [SetTheory V] (a : V) : True ∧ a = a :=
  ⟨True.intro,Eq.ndrec (motive := fun _ : Decidable (0 = 0) => a = a) rfl
    (Subsingleton.elim (isTrue rfl) (Classical.propDecidable (0 = 0)))⟩

theorem useEquality {V : Type} [SetTheory V] (a b : V) (h : a = b) : a = b := h

theorem pointwiseReflexivity {V : Type} [SetTheory V] (f : V → V) : f = f :=
  funext (fun _ => rfl)

theorem unsupportedEndpoint {V : Type} [SetTheory V] : (none : Option Nat) = none :=
  Eq.ndrec (motive := fun _ : Decidable (0 = 0) => (none : Option Nat) = none) rfl
    (Subsingleton.elim (isTrue rfl) (Classical.propDecidable (0 = 0)))

theorem unsupportedParameter {V : Type} [SetTheory V] (_d : Decidable (0 = 0)) (a : V) : a = a := rfl

end ConLeche.SetTheory.ReflexivityBoundary

open Lean Meta Elab Command Compiler

run_cmd do
  let env ← getEnv
  let (boot,_) ← liftIO (emitNatBootstrap env)
  let roots := #[`ConLeche.SetTheory.ReflexivityBoundary.transportV,
    `ConLeche.SetTheory.ReflexivityBoundary.transportNat,
    `ConLeche.SetTheory.ReflexivityBoundary.transportBool,
    `ConLeche.SetTheory.ReflexivityBoundary.transportProp,
    `ConLeche.SetTheory.ReflexivityBoundary.transportComputed,
    `ConLeche.SetTheory.ReflexivityBoundary.transportNested,
    `ConLeche.SetTheory.ReflexivityBoundary.useEquality,
    `ConLeche.SetTheory.ReflexivityBoundary.pointwiseReflexivity]
  liftTermElabM do
    for name in roots.extract 0 5 do
      let info ← getConstInfo name
      let some proof := info.value? (allowOpaque := true) | throwError "missing source transport proof"
      unless proof.getUsedConstants.contains ``Eq.ndrec do
        throwError "source fixture lost its unsupported intermediate transport: {name}"
      forallTelescope info.type fun xs _ => do
        let source := headBetaNF (mkAppN proof xs)
        let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
          let expected ← inferType source
          let some (_,left,_) := expected.eq? | throwError "fixture is not an equality"
          let replacement ← mkAppOptM ``id #[some expected,some (← mkEqRefl left)]
          checkWithKernel replacement
          let some result ← sourceReflexivityProof? source | throwError "source reflexivity did not apply: {name}"
          unless result.stmt == (← lowerProofType expected) do
            throwError "source reflexivity changed its original target: {name}"
        (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
    let info ← getConstInfo `ConLeche.SetTheory.ReflexivityBoundary.useEquality
    forallTelescope info.type fun xs _ => do
      let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
        unless (← sourceReflexivityProof? xs[4]!).isNone do
          throwError "a recorded equality hypothesis was mistaken for definitional reflexivity"
        unless (← sourceComputationEqualityProof? xs[4]!).isNone do
          throwError "an arbitrary equality hypothesis was mistaken for a computation proof"
        withLocalDeclD `other (← inferType xs[1]!) fun other => do
          let point ← mkAppOptM `ConLeche.SetTheory.pt #[some xs[0]!,some other]
          let reflexivity ← mkEqRefl point
          let source ← mkAppM ``Eq.trans #[reflexivity,reflexivity]
          for computational in [false,true] do
            let rejection ← try
                let _ ← if computational then sourceComputationEqualityProof? source else sourceReflexivityProof? source
                pure none
              catch ex => pure (some (← ex.toMessageData.toString))
            let some message := rejection | throwError "source equality simplification bypassed the exact-instance boundary"
            unless (message.splitOn "unsupported source SetTheory instance").length > 1 do
              throwError "unexpected foreign-instance rejection: {message}"
      (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
    let info ← getConstInfo `ConLeche.SetTheory.ReflexivityBoundary.unsupportedEndpoint
    let some proof := info.value? (allowOpaque := true) | throwError "missing unsupported endpoint fixture"
    forallTelescope info.type fun xs _ => do
      let go : PM Unit := do
        let source := headBetaNF (mkAppN proof xs)
        let rejection ← try
            let _ ← sourceReflexivityProof? source
            pure none
          catch ex => pure (some (← ex.toMessageData.toString))
        let some message := rejection | throwError "source reflexivity admitted an unsupported endpoint type"
        unless (message.splitOn "equality at an unsupported type").length > 1 do
          throwError "unexpected unsupported endpoint rejection: {message}"
      (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
  for (name,fragment) in [(`ConLeche.SetTheory.ReflexivityBoundary.unsupportedEndpoint,"equality at an unsupported type"),
      (`ConLeche.SetTheory.ReflexivityBoundary.unsupportedParameter,"unsupported source type")] do
    match ← liftIO (runThm env name) with
    | .ok _ => throwError "source reflexivity crossed its representation boundary: {name}"
    | .error message =>
      unless (message.splitOn fragment).length > 1 do
        throwError "unexpected source reflexivity rejection: {name}: {message}"
  for definition in ← liftIO takePendingDefs do liftIO (IO.println definition)
  let (_,plan) := (roots.forM (scheduleProof env)).run boot
  let emitted ← liftIO (emitProofs env (plan.order.extract boot.order.size plan.order.size))
  unless emitted.successful do throwError "source reflexivity fixtures failed"
  liftIO (IO.println "-- Source reflexivity: kernel-checked intermediate transport erasure; endpoint/parameter/instance boundaries and nonreflexive hypotheses checked")
