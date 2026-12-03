import Semantic.ConLeche
import Semantic.T
import Semantic.TGModel
import Semantic.TGTheory
import Semantic.RecursionFidelity

/-!
# The con-leche sanity check

Root of the `Semantic` library, the con-leche half of Plan.md. It will prove
that T, the Lean type theory written in MM0, is sound for con-leche's model,
and so consistent. The MM0 side it builds on is the `MM0` library in
`../mm0-lean4`.

The intended final interface is the human-readable, manually reviewed
`main_no_False.mm0`: its definitions and translated `ConLeche.main_no_False` statement determine
the proof obligation. The untrusted `Compiler` produces an `.mmb` against
that fixed target. Semantic checks are independent of compiler execution.

* `Semantic.T`: T itself, `MM0.T : MM0.Env`, the parser's output for
  `T/lean.mm0` (generated from `examples/lean.mm1` by `mm0-lean genmm0`).
* `Semantic.TGModel`: a model of the trusted foundation `settheory/tg.mm0`
  (ZFC plus Tarski–Grothendieck) in any `TG` structure (`model_of`).
* `Semantic.TGTheory`: the whole assumption, con-leche's `SetTheory` plus
  "every set lies in a Grothendieck universe" (`TGTheory`), and a model of
  `tg.mm0` from it alone (`tgModel_of`).
* `Semantic.ConLeche`: checks that the pinned con-leche Fragment builds and
  is importable.
-/
