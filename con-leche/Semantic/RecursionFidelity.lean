import Lean
import Semantic.RecursionSource
import Semantic.TGTheory

/-!
# Independent sanity checks for the finite-trace operation

Read the actual four prefix definition bodies from `recursion.mm1`, interpret
them using the source set operations, and kernel-check their equalities to
the source factories. Native pair predicates use the already checked
`TGTheory.kp_iff` view. This is a local operation correspondence, not a proof
that every compiler expression or ambient function schema denotes correctly.
-/

namespace Semantic.RecursionFidelity

open Lean Meta

private inductive Body where
  | var (name : String)
  | app (name : String) (arguments : List Body)

private partial def Body.toString : Body → String
  | .var name => name
  | .app name arguments => "(" ++ " ".intercalate (name :: arguments.map Body.toString) ++ ")"

private instance : ToString Body := ⟨Body.toString⟩

private partial def parseRecursionTerm (tokens : Array String) (position : Nat) :
    Except String (Body × Nat) := do
  let some token := tokens[position]? | throw "unexpected end of recursion definition"
  if token == "(" then
    let some head := tokens[position + 1]? | throw "missing recursion operator"
    if head == "(" || head == ")" then throw "invalid recursion operator"
    let mut next := position + 2
    let mut arguments := []
    while tokens[next]? != some ")" do
      let (argument,after) ← parseRecursionTerm tokens next
      arguments := arguments ++ [argument]
      next := after
    return (.app head arguments,next + 1)
  if token == ")" then throw "unexpected closing parenthesis"
  return (if ["nzc","nomc"].contains token then .app token [] else .var token,position + 1)

/-- Extract only the math body of a uniquely named actual local definition.
The four production bodies use explicit prefix syntax to remove notation and
associativity ambiguity from this correspondence boundary. -/
private def recursionDefinitionBody (text name : String) : Except String Body := do
  let pieces := text.splitOn s!"@_ local def {name} "
  unless pieces.length == 2 do throw s!"expected exactly one recursion definition: {name}"
  let sections := pieces[1]!.splitOn "$"
  let normalize := fun s : String => String.ofList (s.toList.filter (!·.isWhitespace))
  let header := match name with
    | "nrval" => "(G k v: nat) {.p: nat}: wff ="
    | "nrfun" => "(N G: nat) {.p .q .k .a .b: nat}: wff ="
    | "nrtrace" => "{n r: nat} (F: set n r) (Z: set) (N G: nat) {.k .a .b .s .z .v: nat}: wff ="
    | "nrc" => "{n r: nat} (F: set n r) (Z C: set) {.v .N .G: nat}: set ="
    | _ => ""
  unless !header.isEmpty && normalize sections[0]! == normalize header do
    throw s!"recursion definition telescope changed: {name}"
  let some body := sections[1]? | throw s!"missing math body: {name}"
  let tokens := (((body.replace "\r" "").replace "\n" " ").replace "\t" " ")
    |>.replace "(" " ( " |>.replace ")" " ) "
    |>.splitOn " " |>.filter (!·.isEmpty) |>.toArray
  let (term,position) ← parseRecursionTerm tokens 0
  unless position == tokens.size do throw s!"extra tokens in recursion definition: {name}"
  return term

private structure RecursionMeaning where
  V : Expr
  inst : Expr
  values : List (String × Expr)
  step : Option Expr := none

private def recursionSourceCall (ctx : RecursionMeaning) (name : Name)
    (arguments : Array Expr) : MetaM Expr :=
  mkAppOptM name (#[some ctx.V,some ctx.inst] ++ arguments.map some)

private def recursionVariable (ctx : RecursionMeaning) (name : String) : MetaM Expr := do
  let some value := ctx.values.lookup name | throwError "unbound recursion variable: {name}"
  return value

private partial def recursionMeaning (ctx : RecursionMeaning) (term : Body) : MetaM Expr := do
  match term with
  | .var "F" =>
    let some step := ctx.step | throwError "unexpected recursion step schema"
    return mkApp2 step (← recursionVariable ctx "n") (← recursionVariable ctx "r")
  | .var name => recursionVariable ctx name
  | .app "cv" [value] => recursionMeaning ctx value
  | .app "nzc" [] => recursionSourceCall ctx `ConLeche.SetTheory.empty #[]
  | .app "nomc" [] => recursionSourceCall ctx `ConLeche.SetTheory.omega #[]
  | .app "nsc" [value] =>
    recursionSourceCall ctx `ConLeche.SetTheory.vsucc #[← recursionMeaning ctx value]
  | .app "eq" [left,right] | .app "eqs" [left,right] =>
    mkEq (← recursionMeaning ctx left) (← recursionMeaning ctx right)
  | .app "wel" [left,right] | .app "el" [left,right] | .app "wcel" [left,right] =>
    recursionSourceCall ctx `ConLeche.SetTheory.Mem
      #[← recursionMeaning ctx left,← recursionMeaning ctx right]
  | .app "wkp" [left,right,pair] =>
    let left ← recursionMeaning ctx left
    let right ← recursionMeaning ctx right
    let pair ← recursionMeaning ctx pair
    let witness ← recursionSourceCall ctx `ConLeche.SetTheory.empty #[]
    let inhabited ← mkAppOptM ``Inhabited.mk #[some ctx.V,some witness]
    let certificate ← mkAppOptM `MM0.TGTheory.kp_iff
      #[some ctx.V,some inhabited,some ctx.inst,some left,some right,some pair]
    checkWithKernel certificate
    let certificateType ← inferType certificate
    unless certificateType.isAppOfArity ``Iff 2 do throwError "invalid pair correspondence"
    let normalized := certificateType.getAppArgs[1]!
    let expected ← mkEq pair (← recursionSourceCall ctx `ConLeche.SetTheory.kpair #[left,right])
    unless ← isDefEq normalized expected do throwError "native pair correspondence changed"
    return expected
  | .app "an" [left,right] =>
    return mkAnd (← recursionMeaning ctx left) (← recursionMeaning ctx right)
  | .app "im" [left,right] =>
    return mkForall .anonymous .default (← recursionMeaning ctx left) (← recursionMeaning ctx right)
  | .app "al" [.var name,body] | .app "ex" [.var name,body] =>
    withLocalDeclD name.toName ctx.V fun value => do
      let body ← recursionMeaning {ctx with values := (name,value) :: ctx.values} body
      if term matches .app "al" _ then mkForallFVars #[value] body
      else mkAppM ``Exists #[← mkLambdaFVars #[value] body]
  | .app "sbs" [.var actual,.var formal,body] =>
    let value ← recursionVariable ctx actual
    recursionMeaning {ctx with values := (formal,value) :: ctx.values} body
  | .app "nrval" arguments =>
    recursionSourceCall ctx `Semantic.Source.TraceValue (← arguments.toArray.mapM (recursionMeaning ctx))
  | .app "nrfun" arguments =>
    recursionSourceCall ctx `Semantic.Source.TraceFunction (← arguments.toArray.mapM (recursionMeaning ctx))
  | .app "nrtrace" [.var index,.var previous,step,seed,endpoint,graph] =>
    let step ← withLocalDeclD `index ctx.V fun i =>
      withLocalDeclD `previous ctx.V fun a => do
        let body ← recursionMeaning {ctx with values := (index,i) :: (previous,a) :: ctx.values} step
        mkLambdaFVars #[i,a] body
    recursionSourceCall ctx `Semantic.Source.FiniteTrace
      #[step,← recursionMeaning ctx seed,← recursionMeaning ctx endpoint,← recursionMeaning ctx graph]
  | .app "gch" [.app "ab" [.var name,body]] =>
    let predicate ← withLocalDeclD name.toName ctx.V fun value => do
      let body ← recursionMeaning {ctx with values := (name,value) :: ctx.values} body
      mkLambdaFVars #[value] body
    let witness ← recursionSourceCall ctx `ConLeche.SetTheory.empty #[]
    let inhabited ← mkAppOptM ``Nonempty.intro #[some ctx.V,some witness]
    mkAppOptM ``Classical.epsilon #[some ctx.V,some inhabited,some predicate]
  | .app "ifc" [condition,left,right] =>
    let condition ← recursionMeaning ctx condition
    let decision ← mkAppM ``Classical.propDecidable #[condition]
    mkAppOptM ``ite #[some ctx.V,some condition,some decision,
      some (← recursionMeaning ctx left),some (← recursionMeaning ctx right)]
  | _ => throwError "unsupported operation in checked recursion body: {term}"

/-- Check each actual definition body in a general source context. In
particular, a changed conjunction, substitution, or off-domain default must
not silently keep an old correspondence certificate. -/
def checkRecursionDefinitions (text : String) : MetaM Unit := do
  for (name,source,variables) in [
      ("nrval",`Semantic.Source.TraceValue,["G","k","v"]),
      ("nrfun",`Semantic.Source.TraceFunction,["N","G"]),
      ("nrtrace",`Semantic.Source.FiniteTrace,["F","Z","N","G"]),
      ("nrc",`Semantic.Source.traceRec,["F","Z","C"])] do
    let body ← match recursionDefinitionBody text name with
      | .ok body => pure body
      | .error message => throwError message
    let info ← getConstInfo source
    -- TGTheory's target model has carrier V : Type. The source correspondence
    -- theorems themselves remain universe-polymorphic.
    let levels := info.levelParams.map (fun _ => Level.zero)
    let constant := mkConst source levels
    let type := info.type.instantiateLevelParams info.levelParams levels
    forallTelescope type fun fields _ => do
      let args := fields.extract 2 fields.size
      unless args.size == variables.length do throwError "recursion source telescope changed: {source}"
      let ctx : RecursionMeaning := {
        V := fields[0]!
        inst := fields[1]!
        values := variables.zip args.toList
        step := if variables.contains "F" then some args[0]! else none }
      let interpreted ← recursionMeaning ctx body
      let expected := mkAppN constant fields
      let equality ← mkEq interpreted expected
      let proof ← mkAppOptM ``id #[some equality,some (← mkEqRefl expected)]
      checkWithKernel (← mkLambdaFVars fields proof)

end Semantic.RecursionFidelity
