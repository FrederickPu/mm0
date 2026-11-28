import Lower.Proof
import ConLeche.SetTheory.Derive.Pair

/-!
# `lower`: the lowering compiler's command line

    lake exe lower stmt NAME…     the lowered MM0 statements
    lake exe lower thm NAME…      MM1 theorems (statement and proof)
    lake exe lower mod MODULE     every theorem of a module, in order: the MM1
                                  theorems on stdout, a status line per theorem
                                  on stderr
-/

open Lean Meta Lower

def runThm (env : Environment) (n : Name) : IO (Except String String) := do
  let r ← ((lowerTheorem n).run' {} |>.toIO { fileName := "", fileMap := default } { env }).toBaseIO
  return match r with
    | .ok (s, _) => .ok s
    | .error e => .error (toString e)

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `ConLeche.SetTheory.Derive.Pair }] {}
  let mode :: names := args | IO.eprintln "usage: lower (stmt|thm|mod) NAME…"; return 2
  let mut ok := true
  if mode == "mod" then
    for m in names do
      let some idx := env.getModuleIdx? m.toName | IO.eprintln s!"{m}: no such module"; return 1
      let mut good := 0; let mut bad := 0
      let all := env.header.moduleData[idx.toNat]!.constNames.filter fun n =>
        !n.isInternal && (match env.find? n with | some (.thmInfo _) => true | _ => false)
      -- dependency order within the module
      let mut done : NameSet := {}
      let mut order : Array Name := #[]
      let mut todo := all.toList
      while !todo.isEmpty do
        let ready := todo.filter fun n => match env.find? n with
          | some (.thmInfo t) => t.value.getUsedConstants.all fun d => !all.contains d || done.contains d || d == n
          | _ => true
        let ready := if ready.isEmpty then [todo.head!] else ready
        for n in ready do done := done.insert n; order := order.push n
        todo := todo.filter (!ready.contains ·)
      for n in order do
        let some (.thmInfo _) := env.find? n | continue
        if n.isInternal then continue
        if handPorted.contains n then IO.eprintln s!"hand {n}"; continue
        match ← runThm env n with
        | .ok s => IO.println s; IO.println ""; good := good + 1; IO.eprintln s!"ok   {n}"
        | .error e => bad := bad + 1; IO.eprintln s!"FAIL {n}: {(e.take 300).toString}"
      IO.eprintln s!"{m}: {good} lowered, {bad} failed"
    return 0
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
        match ← runThm env n with
        | .ok s => IO.println s
        | .error e => IO.eprintln s!"{a}: {e}"; ok := false
  return if ok then 0 else 1
