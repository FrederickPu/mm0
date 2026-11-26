# Census of con-leche's exported proofs (Plan.md, L1)

`fragment-report.txt` is the census of con-leche's whitepaper Fragment: the
declarations `Fragment.model_exists` and `Fragment.no_false_constant` need,
with all their dependencies (Lean core included), as exported by
`lean4export` (shipped with the Lean toolchain).

To regenerate (from `mm0-sanity/`, after `lake build`):

    lake env leanexport Fragment -- Fragment.model_exists Fragment.no_false_constant > fragment.ndjson
    lake env lean --run Census.lean fragment.ndjson > census/fragment-report.txt

The export itself (~80 MB) is not checked in.

Constant counts in the report are per distinct `const` node (name and universe
levels), so they show which constants occur, not how often.
