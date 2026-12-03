import Compiler.Basic
import Semantic.ModelSource

/-!
# Source model-field metadata

Discover natural-indexed data fields and their associated proof fields from
the source structure. Their graph parameters represent the supplied fields,
not a canonical replacement instance. Proof/definition dependencies decide
which fields a declaration needs.
-/

namespace Compiler

open Lean Meta

structure SourceField where
  projection : Name
  index : Nat
  laws : Array Name := #[]
  deriving Inhabited

structure ModelField where
  spec : SourceField
  source : Expr
  sourceGraph : Expr
  sourceValue : Expr
  applicationLaw : Expr
  valueLaw : Expr
  graphLaw : Expr
  graph : M

structure ModelLaw where
  source : Expr
  statement : M
  hypothesis : FVarId
  component : Nat
  components : Nat

/-- Classify only a field shape for which a source graph producer is available.
Other data-field shapes remain unsupported rather than receiving invented values. -/
def sourceFields (V inst : Expr) : MetaM (Array SourceField) := do
  let env ← getEnv
  let some info := getStructureInfo? env `ConLeche.SetTheory | return #[]
  let projections := (List.range info.fieldNames.size).filterMap info.getProjFn?
  let mut fields := #[]
  for name in projections do
    let value ← mkAppOptM name #[some V, some inst]
    let type ← inferType value
    let supported ← forallTelescopeReducing type fun xs result => do
      if xs.size != 1 then return false
      return (← isDefEq (← inferType xs[0]!) (mkConst ``Nat)) && (← isDefEq result V)
    if supported then
      let some projection := env.getProjectionFnInfo? name | continue
      let mut laws := #[]
      for lawName in projections do
        let law ← mkAppOptM lawName #[some V, some inst]
        let lawType ← inferType law
        let mentions := lawType.getUsedConstants.contains name ||
          (lawType.find? fun e => match e with
            | .proj `ConLeche.SetTheory i _ => i == projection.i
            | _ => false).isSome
        if (← Meta.isProp lawType) && mentions then
          laws := laws.push lawName
      fields := fields.push { projection := name, index := projection.i, laws }
  return fields

/-- Follow actual source dependencies, leaving hand-implemented primitives at
their declared boundary instead of following their superseded source proofs. -/
partial def requiredModelFields (root : Name) (fields : Array SourceField)
    (leaves : List Name) : MetaM (Array SourceField) := do
  let env ← getEnv
  let rec visit (name : Name) : StateM (NameSet × List Nat) Unit := do
    let (seen, _) ← get
    if seen.contains name || leaves.contains name then return
    modify fun s => (s.1.insert name, s.2)
    if let some field := fields.find? (·.projection == name) then
      modify fun s => (s.1, field.index :: s.2)
    unless (`ConLeche).isPrefixOf name do return
    let some ci := env.find? name | return
    for e in [some ci.type, ci.value? (allowOpaque := true)] do
      if let some e := e then
        let indices := fields.filter fun field => (e.find? fun x => match x with
          | .proj `ConLeche.SetTheory i _ => i == field.index
          | _ => false).isSome
        modify fun s => (s.1, indices.toList.map (·.index) ++ s.2)
        for dependency in e.getUsedConstants do visit dependency
  let (_, (_, used)) := (visit root).run ({}, [])
  return fields.filter (used.contains ·.index)

def bindModelField (spec : SourceField) (V inst : Expr) (graph : M) : MetaM ModelField := do
  let source ← mkAppOptM spec.projection #[some V, some inst]
  let sourceGraph ← mkAppOptM `Semantic.Source.natFunctionGraph #[some V, some inst, some source]
  let sourceValue ← mkAppOptM `Semantic.Source.natFunctionValue #[some V, some inst, some source]
  let applicationLaw ← mkAppOptM `Semantic.Source.natFunctionGraph_apply #[some V, some inst, some source]
  let valueLaw ← mkAppOptM `Semantic.Source.natFunctionValue_apply #[some V, some inst, some source]
  let graphLaw ← mkAppOptM `Semantic.Source.natFunctionGraph_graph #[some V, some inst, some source]
  checkWithKernel applicationLaw
  checkWithKernel valueLaw
  checkWithKernel graphLaw
  return { spec, source, sourceGraph, sourceValue, applicationLaw, valueLaw, graphLaw, graph }

end Compiler
