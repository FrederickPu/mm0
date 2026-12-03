import Compiler.Proof
import ConLeche.SetTheory.Derive.Universe
import ConLeche.SetTheory.Derive.TypeU
import ConLeche.SetTheory.Derive.Choice
import ConLeche.SetTheory.Derive.Natrec
import ConLeche.SetTheory.Derive.Lfp
import ConLeche.SetTheory.Derive.LfpTuple
import ConLeche.SetTheory.Derive.Quot
import ConLeche.SetTheory.Derive.Sigma
import ConLeche.SetModel.Ops

/-!
# `lower`: the lowering compiler's command line

    lake exe lower stmt NAME…     the lowered MM0 statements
    lake exe lower thm NAME…      MM1 theorems (statement and proof)
    lake exe lower mod MODULE     every theorem of a module, in order: the MM1
                                  theorems on stdout, a status line per theorem
                                  on stderr
-/

open Lean Meta Compiler

def runThm (env : Environment) (n : Name) : IO (Except String String) := do
  let r ← ((lowerTheorem n).run' {} |>.toIO { fileName := "", fileMap := default } { env }).toBaseIO
  return match r with
    | .ok (s, _) => .ok s
    | .error e => .error (toString e)

/-- The same user-facing theorem declarations accepted by module mode.
Internal implementation lemmas are traversed, but lowered through their users. -/
def moduleTheorem (env : Environment) (n : Name) : Bool :=
  !n.isInternal && (match env.find? n with | some (.thmInfo _) => true | _ => false) &&
  !env.isProjectionFn n &&
  !(match n with
    | .str _ s => ["injEq", "inj", "sizeOf_spec", "ext_iff", "ext"].contains s &&
      (n.getPrefix.isStr && n.getPrefix.getString! == "mk")
    | _ => false)

structure ProofSchedule where
  visited : NameSet := {}
  order : Array Name := #[]
  deriving Inhabited

/-- Postorder over referenced ConLeche constants. Following definitions and
internal lemmas also finds theorem citations hidden by proof inlining. Bridge
implementations are leaves: their original Lean proofs are not dependencies. -/
partial def scheduleProof (env : Environment) (n : Name) : StateM ProofSchedule Unit := do
  if !((`ConLeche).isPrefixOf n) || (← get).visited.contains n then return
  modify fun s => { s with visited := s.visited.insert n }
  if handPorted.contains n then return
  let some ci := env.find? n | return
  for d in ci.type.getUsedConstants do scheduleProof env d
  if let some value := ci.value? (allowOpaque := true) then
    for d in value.getUsedConstants do scheduleProof env d
  if moduleTheorem env n then
    modify fun s => { s with order := s.order.push n }

def theoremModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => n.getPrefix

def natBootstrapRoots : Array Name :=
  #[`ConLeche.SetTheory.not_mem_empty, `ConLeche.SetTheory.mem_vsucc,
    `ConLeche.IsTGUniverse.inductive_self]

/-- Source laws used by generic proposition-value instantiation and coercion.
These references arise from proof translation, not necessarily the Lean term. -/
def propBootstrapRoots : Array Name :=
  #[`ConLeche.SetTheory.pt_mem_truthVal, `ConLeche.SetTheory.of_mem_truthVal,
    `ConLeche.SetTheory.truthVal_mem_univZero]

/-- Generic finite proof conversion uses the actual source beta and tag
injectivity laws, even when the source theorem body does not cite them. -/
def finiteProofRoots : Array Name :=
  #[`ConLeche.SetModel.app_lamV, `ConLeche.SetTheory.Tower.inj_inj]

structure ProofEmission where
  counts : Std.HashMap Name (Nat × Nat) := {}
  modules : Array Name := #[]
  successful : Bool := true
  deriving Inhabited

def emitProofs (env : Environment) (order : Array Name)
    (initial : ProofEmission := {}) : IO ProofEmission := do
  let mut result := initial
  for n in order do
    let m := theoremModule env n
    if !result.modules.contains m then result := { result with modules := result.modules.push m }
    let (good,bad) := result.counts[m]?.getD (0,0)
    IO.eprintln s!"try  {n}"
    match ← runThm env n with
    | .ok text =>
      for d in ← takePendingDefs do IO.println d; IO.println ""
      IO.println text; IO.println ""
      result := { result with counts := result.counts.insert m (good + 1,bad) }
      IO.eprintln s!"ok   {n}"
    | .error e =>
      result := { result with counts := result.counts.insert m (good,bad + 1), successful := false }
      IO.eprintln s!"FAIL {n}: {(e.take 150).toString} … {(e.drop (e.length - 400)).toString}"
  return result

/-- Resolve the tracked fragment from a project directory, independent of the
invocation directory or the executable basename. -/
partial def findNatPrelude (dir : System.FilePath) : IO (Option System.FilePath) := do
  for path in #[dir / "settheory" / "nat-prelude.mm1", dir / "con-leche" / "settheory" / "nat-prelude.mm1"] do
    if ← path.pathExists then return some path
  match dir.parent with
  | some parent => if parent != dir then findNatPrelude parent else pure none
  | none => pure none

def emitNatBootstrap (env : Environment) : IO (ProofSchedule × ProofEmission) := do
  natPreludeAvailable.set false
  let roots := natBootstrapRoots ++ propBootstrapRoots
  for n in roots do
    unless moduleTheorem env n do throw (IO.userError s!"Nat bootstrap theorem unavailable: {n}")
  let (_, boot) := (roots.forM (scheduleProof env)).run {}
  let emitted ← emitProofs env boot.order
  unless emitted.successful do
    throw (IO.userError "Nat bootstrap failed; nat-prelude.mm1 was not emitted")
  let cwd ← IO.currentDir
  let path? ← findNatPrelude cwd
  let path? ← match path? with
    | some path => pure (some path)
    | none => findNatPrelude ((← IO.appPath).parent.getD cwd)
  let some path := path? | throw (IO.userError "cannot locate project settheory/nat-prelude.mm1")
  let fragment ← IO.FS.readFile path
  IO.println (fragment.replace "\r" "")
  IO.println ""
  let recursionPath := path.parent.getD cwd / "recursion-nat.mm1"
  let recursionFragment ← IO.FS.readFile recursionPath
  IO.println (recursionFragment.replace "\r" "")
  IO.println ""
  natPreludeAvailable.set true
  IO.eprintln "ok   Nat proof bootstrap: nat-prelude.mm1 emitted"
  let (_,complete) := (finiteProofRoots.forM (scheduleProof env)).run boot
  let emitted ← emitProofs env (complete.order.extract boot.order.size complete.order.size) emitted
  unless emitted.successful do
    throw (IO.userError "generic finite proof dependencies failed")
  return (complete,emitted)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- Equation-compiler metadata is stored in persistent environment extensions.
  -- This is the untrusted compiler entry point, not a trusted proof component.
  enableInitializersExecution
  let env ← importModules #[{ module := `ConLeche.SetTheory.Derive.Universe },
    { module := `ConLeche.SetTheory.Derive.TypeU },
    { module := `ConLeche.SetTheory.Derive.Choice },
    { module := `ConLeche.SetTheory.Derive.Natrec },
    { module := `ConLeche.SetTheory.Derive.Lfp },
    { module := `ConLeche.SetTheory.Derive.LfpTuple },
    { module := `ConLeche.SetTheory.Derive.Quot },
    { module := `ConLeche.SetTheory.Derive.Sigma },
    { module := `ConLeche.SetModel.Ops },
    { module := `Semantic.ModelSource },
    { module := `Semantic.FiniteSource }] {} (loadExts := true)
  let mode :: names := args | IO.eprintln "usage: lower (stmt|thm|mod) NAME…"; return 2
  let bootstrap ← if mode == "stmt" || mode == "sch" then
      pure (some ((default : ProofSchedule), (default : ProofEmission)))
    else
      try pure (some (← emitNatBootstrap env))
      catch e => IO.eprintln s!"FAIL {e}"; pure none
  let some (boot,emitted) := bootstrap | return 1
  let mut ok := true
  if mode == "mod" then
    let names := names.eraseDups
    let mut roots : Array Name := #[]
    let mut modules := names.map String.toName |>.toArray
    for m in names do
      let some idx := env.getModuleIdx? m.toName | IO.eprintln s!"{m}: no such module"; return 1
      roots := roots ++ env.header.moduleData[idx.toNat]!.constNames.filter (moduleTheorem env)
    let (_, plan) := (roots.forM (scheduleProof env)).run boot
    for n in roots do
      if handPorted.contains n then IO.eprintln s!"hand {n}"
    let emitted ← emitProofs env (plan.order.extract boot.order.size plan.order.size) emitted
    for m in emitted.modules do
      if !modules.contains m then modules := modules.push m
    for m in modules do
      let (good,bad) := emitted.counts[m]?.getD (0,0)
      IO.eprintln s!"{m}: {good} lowered, {bad} failed"
    return 0
  for a in names.eraseDups do
    let n := a.toName
    match env.find? n with
    | none => IO.eprintln s!"{a}: not found"; ok := false
    | some ci =>
      if mode == "sch" then
        let r ← ((lowerSchema n).run' {} |>.toIO { fileName := "", fileMap := default } { env }).toBaseIO
        match r with
        | .ok (s, _) => IO.println s
        | .error e => IO.eprintln s!"{a}: {toString e}"; ok := false
      else if mode == "stmt" then
        match (lowerStatement ci.type).run' 0 with
        | .ok m => IO.println s!"{a}: {m}"
        | .error e => IO.eprintln s!"{a}: {e}"; ok := false
      else
        if boot.order.contains n then continue
        IO.eprintln s!"try  {n}"
        match ← runThm env n with
        | .ok s =>
          for d in ← takePendingDefs do IO.println d; IO.println ""
          IO.println s
        | .error e => IO.eprintln s!"{a}: {e}"; ok := false
  return if ok then 0 else 1
