import Compiler.Proof

/-!
# The untrusted con-leche lowering compiler

Executable translation machinery lives in `Compiler/`; the command-line
entry point is `Compiler.Main` (`lake exe lower`). Mathematical source
representations, embedding proofs, and independent checks live in `Semantic/`.
The final proof obligation is the manually reviewed `main_no_False.mm0`
described in Plan.md, not a statement selected by the compiler.
-/
