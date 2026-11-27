import Lower.Proof
import ConLeche.SetTheory.Derive.Pair

/-!
# `lower`: the lowering compiler's command line

    lake exe lower stmt NAME…     the lowered MM0 statements
    lake exe lower thm NAME…      MM1 theorems (statement and proof)
-/

open Lean Meta Lower

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `ConLeche.SetTheory.Derive.Pair }] {}
  let mode :: names := args | IO.eprintln "usage: lower (stmt|thm) NAME…"; return 2
  let mut ok := true
  for a in names do
    let n := a.toName
    match env.find? n with
    | none => IO.eprintln s!"{a}: not found"; ok := false
    | some ci =>
      if mode == "stmt" then
        match (lowerStatement ci.type).run' 0 with
        | .ok m => IO.println s!"{a}: {m}"
        | .error e => IO.eprintln s!"{a}: {e}"; ok := false
      else
        let r ← ((lowerTheorem n).run' {} |>.toIO { fileName := "", fileMap := default } { env }).toBaseIO
        match r with
        | .ok (s, _) => IO.println s
        | .error e => IO.eprintln s!"{a}: {e}"; ok := false
  return if ok then 0 else 1
