import Semantic.RecursionFidelity

/-! Correspondence checks consume the actual production definition bodies.
Semantic mutations must invalidate the source certificates. -/

open Lean Meta Elab Command Semantic.RecursionFidelity

run_cmd do
  let text ← liftIO (IO.FS.readFile "settheory/recursion.mm1")
  liftTermElabM do
    checkRecursionDefinitions text
    for (label,before,after) in [
        ("pair coordinates","wkp k v p","wkp v k p"),
        ("trace uniqueness","(eq a b)","(eq a a)"),
        ("step substitution","(sbs a r F)","(sbs k r F)"),
        ("schema telescope","{n r: nat} (F: set n r)","{r n: nat} (F: set n r)"),
        ("domain guard","(wcel C nomc)","(wcel Z nomc)"),
        ("off-domain default","nzc) $;","Z) $;")] do
      let changed := text.replace before after
      if changed == text then throwError "fidelity mutation did not match: {label}"
      let rejected ← try
          checkRecursionDefinitions changed
          pure false
        catch _ => pure true
      unless rejected do throwError "recursion source certificate accepted changed {label}"
    let duplicate := text ++ "\n@_ local def nrval (G k v: nat): wff = $ (eq k v) $;\n"
    let rejected ← try
        checkRecursionDefinitions duplicate
        pure false
      catch _ => pure true
    unless rejected do throwError "recursion source certificate accepted a duplicate definition"
  logInfo "actual recursion definitions: kernel-checked; seven changed-definition cases rejected"

example {V : Type} [ConLeche.SetTheory V] (Z s C : V) :
    Semantic.Source.traceRec (fun k a => ConLeche.SetTheory.app (ConLeche.SetTheory.app s k) a) Z C =
      ConLeche.SetTheory.natrec Z s C :=
  Semantic.Source.traceRec_eq_natrec Z s C

example {V : Type} [ConLeche.SetTheory V] {level : Nat} {M Z s C : V}
    (hM : ConLeche.SetTheory.Mem M (ConLeche.SetModel.natMotiveSpace V level))
    (hZ : ConLeche.SetTheory.Mem Z (ConLeche.SetTheory.app M ConLeche.SetTheory.natzero))
    (hs : ConLeche.SetTheory.Mem s (ConLeche.SetModel.natStepSpace V M))
    (hC : ConLeche.SetTheory.Mem C ConLeche.SetTheory.omega) :
    ConLeche.SetTheory.app (ConLeche.SetTheory.app (ConLeche.SetTheory.app
      (ConLeche.SetTheory.app (ConLeche.SetModel.natRecV V level) M) Z) s) C =
      Semantic.Source.traceRec (fun k a => ConLeche.SetTheory.app (ConLeche.SetTheory.app s k) a) Z C :=
  Semantic.Source.natRecV_app_traceRec hM hZ hs hC

example {V : Type} [ConLeche.SetTheory V] (Z : V) (step : Nat → V → V) (n : Nat) :
    Nat.rec (motive := fun _ => V) Z step n =
      Semantic.Source.traceRec (fun k a => ConLeche.SetTheory.Tower.natFibre (fun j => step j a) k)
        Z (ConLeche.SetTheory.vnat n) :=
  Semantic.Source.natRecV_result_eq_traceRec step Z n

example {V : Type} [ConLeche.SetTheory V] (Z : Nat) (step : Nat → Nat → Nat) (n : Nat) :
    (ConLeche.SetTheory.vnat (Nat.rec (motive := fun _ => Nat) Z step n) : V) =
      Semantic.Source.traceRec (Semantic.Source.encodedNatStep (ConLeche.SetTheory.vnat (V := V)) Z step)
        (ConLeche.SetTheory.vnat Z) (ConLeche.SetTheory.vnat n) :=
  Semantic.Source.nativeNatRec_eq_traceRec step Z n

run_cmd do
  for name in #[`Semantic.Source.traceRec_eq_natrec,`Semantic.Source.natRecV_app_traceRec,
      `Semantic.Source.natRecV_result_eq_traceRec,`Semantic.Source.encodedNatRecV_app,
      `Semantic.Source.nativeNatRec_eq_traceRec] do
    let axioms ← liftCoreM (Lean.collectAxioms name)
    unless axioms.all (#[``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError "unexpected recursion correspondence axiom: {name}: {axioms}"
