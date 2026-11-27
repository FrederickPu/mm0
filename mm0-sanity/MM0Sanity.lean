import MM0Sanity.ConLeche
import MM0Sanity.T
import MM0Sanity.TGModel
import MM0Sanity.TGTheory

/-!
# The con-leche sanity check

Root of the `MM0Sanity` library, the con-leche half of Plan.md. It will prove
that T, the Lean type theory written in MM0, is sound for con-leche's model,
and so consistent. The MM0 side it builds on is the `MM0` library in
`../mm0-lean4`.

* `MM0Sanity.T`: T itself, `MM0.T : MM0.Env`, the parser's output for
  `T/lean.mm0` (generated from `examples/lean.mm1` by `mm0-lean genmm0`).
* `MM0Sanity.TGModel`: a model of the trusted foundation `settheory/tg.mm0`
  (ZFC plus Tarski–Grothendieck) in any `TG` structure (`model_of`).
* `MM0Sanity.TGTheory`: the whole assumption, con-leche's `SetTheory` plus
  "every set lies in a Grothendieck universe" (`TGTheory`), and a model of
  `tg.mm0` from it alone (`tgModel_of`).
* `MM0Sanity.ConLeche`: checks that the pinned con-leche Fragment builds and
  is importable.
-/
