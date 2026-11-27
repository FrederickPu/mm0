import Lower.Basic
import ConLeche.SetTheory.Derive.Pair

/-!
# `lower`: the lowering compiler's command line

    lake exe lower NAME…

prints, for each con-leche theorem `NAME`, its lowered MM0 statement.
-/

open Lean Lower

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `ConLeche.SetTheory.Derive.Pair }] {}
  let mut ok := true
  for a in args do
    let n := a.toName
    match env.find? n with
    | none => IO.eprintln s!"{a}: not found"; ok := false
    | some ci =>
      match (lowerStatement ci.type).run' 0 with
      | .ok m => IO.println s!"{a}: {m}"
      | .error e => IO.eprintln s!"{a}: {e}"; ok := false
  return if ok then 0 else 1
