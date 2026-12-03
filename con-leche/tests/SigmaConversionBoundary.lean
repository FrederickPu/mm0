import Compiler.Main

/-! Checked transport compares the actually lowered base with a motive that
was lowered before its natural index was specialized. Both source Sigma
bases and an independent enum exercise natural computation followed by finite
function beta/constructor selection. -/

namespace ConLeche.SetTheory.SigmaConversionBoundary

inductive Regime where
  | first
  | second
  | third

def regimeAt : Nat → Regime
  | 0 => .third
  | _ + 1 => .first

def observe (r : Regime) (P Q R : Prop) : Prop :=
  Regime.rec (motive := fun _ => Prop) P Q R r

theorem enumZeroTransport {V : Type} [SetTheory V] (n : Nat) (h : 0 = n)
    (P Q R : Prop) (hr : R) : observe (regimeAt n) P Q R :=
  h ▸ (show observe (regimeAt 0) P Q R from hr)

theorem enumSuccessorTransport {V : Type} [SetTheory V] (m n : Nat) (h : m.succ = n)
    (P Q R : Prop) (hp : P) : observe (regimeAt n) P Q R :=
  h ▸ (show observe (regimeAt m.succ) P Q R from hp)

theorem enumNonzero {V : Type} [SetTheory V] (n : Nat) (hn : n ≠ 0) : regimeAt n = Regime.first :=
  Eq.ndrec (motive := fun _ : Decidable (n = 0) => regimeAt n = Regime.first)
    (by cases n with | zero => exact False.elim (hn rfl) | succ _ => rfl)
    (Subsingleton.elim (inferInstance : Decidable (n = 0)) (Classical.propDecidable (n = 0)))

theorem enumNonzeroReversed {V : Type} [SetTheory V] (n : Nat) (hn : 0 ≠ n) : regimeAt n = Regime.first := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ _ => rfl

noncomputable def regimeCycle (seed : Regime) (n : Nat) : Regime :=
  Nat.rec (motive := fun _ => Regime) seed
    (fun _ previous => Regime.rec (motive := fun _ => Regime) .second .third .first previous) n

theorem decisionNonzero {V : Type} [SetTheory V] (n : Nat) (hn : n ≠ 0) : decide (n = 0) = false := by
  simp only [hn,decide_false]

theorem constantAmbient {V : Type} [SetTheory V] (F Z : V) (n : Nat) (hn : n ≠ 0) :
    Nat.rec (motive := fun _ => V) Z (fun _ _ => F) n = F := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ _ => rfl

theorem sigmaZero {V : Type} [SetTheory V] (A : V) (B : V → V) :
    Fib (decide (0 = 0)) (sigmaSet 0 A B) := by
  change sigmaSet 0 A B ∈ˢ univZero
  rw [sigmaSet_zero]
  exact truthVal_mem_univZero _

theorem sigmaZeroTransport {V : Type} [SetTheory V] (n : Nat) (h : 0 = n) (A : V) (B : V → V) :
    Fib (decide (n = 0)) (sigmaSet n A B) :=
  h ▸ sigmaZero A B

theorem unitZero {V : Type} [SetTheory V] : Fib (decide (0 = 0)) (unitSetAt 0 : V) := by
  change unitSetAt 0 ∈ˢ univZero
  rw [unitSetAt_zero, ← univ_zero]
  exact unitSet_mem_univ 0

theorem unitZeroTransport {V : Type} [SetTheory V] (n : Nat) (h : 0 = n) :
    Fib (decide (n = 0)) (unitSetAt n : V) :=
  h ▸ (unitZero (V := V))

end ConLeche.SetTheory.SigmaConversionBoundary

open Lean Meta Elab Command Compiler

run_cmd do
  let env ← getEnv
  let (boot,_) ← liftIO (emitNatBootstrap env)
  liftTermElabM do
    let info ← getConstInfo `ConLeche.SetTheory.SigmaConversionBoundary.enumSuccessorTransport
    forallTelescope info.type fun xs _ => do
      let zero := mkNatLit 0
      let successor := mkApp (mkConst ``Nat.succ) xs[2]!
      for index in [zero,successor] do
        -- Zero selects R, successor selects P. No target statement is
        -- introduced as a premise.
        let code := mkApp (mkConst `ConLeche.SetTheory.SigmaConversionBoundary.regimeAt) index
        let observed := mkAppN (mkConst `ConLeche.SetTheory.SigmaConversionBoundary.observe)
          #[code,xs[5]!,xs[6]!,xs[7]!]
        let expected := if index == zero then xs[7]! else xs[5]!
        let equation ← mkEq observed expected
        let checked ← mkAppOptM ``id #[some equation,some (← mkEqRefl expected)]
        checkWithKernel checked
    let info ← getConstInfo `ConLeche.SetTheory.SigmaConversionBoundary.unitZeroTransport
    forallTelescope info.type fun xs _ => do
      let go : PM Unit := do
        let type := mkConst `ConLeche.SetTheory.SigmaConversionBoundary.Regime
        let some view ← finiteView? type | throwError "missing independent enum view"
        withLocalDeclD `untypedMajor type fun major => do
          let motive ← mkLambdaFVars #[major] xs[0]!
          let point ← mkAppOptM `ConLeche.SetTheory.pt #[some xs[0]!,some xs[1]!]
          let call ← mkAppOptM `ConLeche.SetTheory.SigmaConversionBoundary.Regime.rec
            #[some motive,some point,some point,some point,some major]
          checkWithKernel call
          withReader (fun ctx => {ctx with sets := [(major.fvarId!,"untypedMajor")],finiteProofViews := [view]}) do
            let encoded ← lC call
            unless (← finiteDeepBeta? encoded).isNone do
              throwError "encoded finite application invented membership for an arbitrary value"
      (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
    liftM (IO.println "-- Source transport conversion: zero/successor enum observations kernel-checked")
    liftM (IO.println "-- Source transport conversion: arbitrary finite values still require domain-membership evidence")
    let info ← getConstInfo `ConLeche.SetTheory.SigmaConversionBoundary.enumNonzero
    let some proof := info.value? (allowOpaque := true) | throwError "missing nonzero source proof"
    unless proof.getUsedConstants.contains ``Eq.ndrec do
      throwError "nonzero regression lost its unsupported intermediate transport"
    forallTelescope info.type fun xs body => do
      let source := headBetaNF (mkAppN proof xs)
      let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
        unless (← sourceReflexivityProof? source).isNone do
          throwError "nonzero regression became definitionally reflexive"
        let target ← lowerProofType body
        let .app "eqs" [iteration,_] := target | throwError "missing nonzero iteration equality"
        let .app "nrc" [.var n,.var r,step,_,_] := iteration | throwError "nonzero source is not represented by nrc"
        if step.vars.contains n || step.vars.contains r then throwError "nonzero regression lost its constant step"
        let some result ← sourceComputationEqualityProof? source | throwError "contextual nonzero equality was not proved"
        unless result.stmt == target do throwError "contextual computation changed its source statement"
        let ctx ← read
        unless !(ctx.hyps.any (·.2 == target)) do throwError "nonzero test already assumes its desired equality"
        for (label,context) in [
            ("nonzero evidence",{ctx with hyps := ctx.hyps.filter (·.1 != xs[3]!.fvarId!)}),
            ("natural-index evidence",{ctx with hyps := ctx.hyps.filter (·.1 != xs[2]!.fvarId!)})] do
          withReader (fun _ => context) do
            unless (← nrcComputation iteration).isNone do
              throwError "constant-step normalization invented {label}"
            unless (← sourceComputationEqualityProof? source).isNone do
              throwError "contextual equality fallback invented {label}"
        let cycle := mkApp2 (mkConst `ConLeche.SetTheory.SigmaConversionBoundary.regimeCycle)
          (mkConst `ConLeche.SetTheory.SigmaConversionBoundary.Regime.third) xs[2]!
        let encoded ← lC cycle
        let .app "nrc" [.var n,.var r,step,_,_] := encoded | throwError "missing previous-dependent iteration"
        unless step.vars.contains n || step.vars.contains r do throwError "dependent-step regression became constant"
        unless (← nrcComputation encoded).isNone do
          throwError "nonzero normalization discarded a genuine step dependency"
      (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
    liftM (IO.println "-- Source nonzero computation: genuine natural/nonzero evidence required; dependent steps retained")
    let info ← getConstInfo `ConLeche.SetTheory.SigmaConversionBoundary.enumNonzeroReversed
    let some proof := info.value? (allowOpaque := true) | throwError "missing reversed nonzero fixture"
    forallTelescope info.type fun xs body => do
      let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
        let some result ← sourceComputationEqualityProof? (headBetaNF (mkAppN proof xs)) |
          throwError "reversed nonzero evidence did not discharge constant-step computation"
        unless result.stmt == (← lowerProofType body) do throwError "reversed nonzero computation changed its target"
      (go {V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[]}).run' 0
  let roots := #[`ConLeche.SetTheory.SigmaConversionBoundary.enumZeroTransport,
    `ConLeche.SetTheory.SigmaConversionBoundary.enumSuccessorTransport,
    `ConLeche.SetTheory.SigmaConversionBoundary.enumNonzero,
    `ConLeche.SetTheory.SigmaConversionBoundary.enumNonzeroReversed,
    `ConLeche.SetTheory.SigmaConversionBoundary.decisionNonzero,
    `ConLeche.SetTheory.SigmaConversionBoundary.constantAmbient,
    `ConLeche.SetTheory.SigmaConversionBoundary.sigmaZeroTransport,
    `ConLeche.SetTheory.SigmaConversionBoundary.unitZeroTransport,
    `ConLeche.SetTheory.Fib_sigmaSet, `ConLeche.SetTheory.Fib_unitSetAt]
  let (_,plan) := (roots.forM (scheduleProof env)).run boot
  let emitted ← liftIO (emitProofs env (plan.order.extract boot.order.size plan.order.size))
  unless emitted.successful do throwError "Sigma/finite transport conversion fixtures failed"
  liftIO (IO.println s!"-- Source transport conversion: all {roots.size} roots and dependencies emitted, including both complete source Sigma Fib roots")
