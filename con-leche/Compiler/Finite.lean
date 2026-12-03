import Compiler.Basic
import Semantic.FiniteSource

/-!
# Metadata-driven constant-functor inductive views

The initial data fragment admits one nonrecursive block with no indices and
only independent proof fields. Parameters are instantiated from the actual
source type. Source tuple/sum factories and their checked carrier-view theorem
fix the representation; there are no datatype-name or constructor-name cases.
-/

namespace Compiler

open Lean Meta

structure FiniteConstructor where
  name : Name
  index : Nat
  propositions : Array Expr
  deriving Inhabited

structure FiniteData where
  type : Expr
  name : Name
  levels : List Level
  parameters : Array Expr
  constructors : Array FiniteConstructor
  deriving Inhabited

structure FiniteValue where
  source : Expr
  lowering : Expr
  equality : Expr
  deriving Inhabited

structure FiniteView where
  spec : FiniteData
  carrier : FiniteValue
  constructors : Array FiniteValue
  deriving Inhabited

/-- Recognize the supported structural fragment. A proposition stored as data
is not a proof field, and recursive/indexed/mutual/nested blocks are not folded
into this constant-functor case. -/
def finiteData? (type : Expr) : MetaM (Option FiniteData) := do
  let type ← whnf type
  let .const name levels := type.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  if info.isUnsafe || info.isRec || info.numNested != 0 || info.numIndices != 0 ||
      info.all != [name] || type.getAppArgs.size != info.numParams then return none
  let .sort level ← whnf (← inferType type) | return none
  unless level.normalize matches .succ _ do return none
  let parameters := type.getAppArgs
  let mut constructors := #[]
  for i in [:info.ctors.length] do
    let ctorName := info.ctors[i]!
    let some (.ctorInfo ctor) := (← getEnv).find? ctorName | return none
    if ctor.isUnsafe || ctor.induct != name || ctor.cidx != i then return none
    let value := mkAppN (mkConst ctorName levels) parameters
    let propositions? ← forallTelescopeReducing (← inferType value) fun fields result => do
      unless fields.size == ctor.numFields && (← isDefEq result type) do return none
      let mut propositions := #[]
      for field in fields do
        unless ← Meta.isProof field do return none
        let proposition ← inferType field
        if fields.any (fun previous => (proposition.find? (· == previous)).isSome) then return none
        propositions := propositions.push proposition
      return some propositions
    let some propositions := propositions? | return none
    constructors := constructors.push { name := ctorName, index := i, propositions }
  return some { type, name, levels, parameters, constructors }

private def sourceCall (name : Name) (V inst : Expr) (args : Array Expr) : MetaM Expr :=
  mkAppOptM name (#[some V, some inst] ++ args.map some)

/-- Check a definitional source view with the kernel, not only the elaborator. -/
private def checkedDefinitionalView (source lowering : Expr) : MetaM FiniteValue := do
  let expected ← mkEq source lowering
  let equality ← mkAppOptM ``id #[some expected, some (← mkEqRefl lowering)]
  checkWithKernel equality
  return { source, lowering, equality }

/-- Instantiate the exact source factory and its semantic carrier equality at
the reflected constructor/proof-field data. The evaluation-friendly expression
contains only the existing source set operations and proposition guards. -/
def finiteView (spec : FiniteData) (V inst : Expr) : MetaM FiniteView := withOptions (fun options => options.setBool `smartUnfolding false) do
  let count := spec.constructors.size
  let empty ← sourceCall `ConLeche.SetTheory.empty V inst #[]
  let point ← sourceCall `ConLeche.SetTheory.pt V inst #[]
  let mut values := #[]
  for ctor in spec.constructors do
    let mut payload := empty
    for _ in [:ctor.propositions.size] do
      payload ← sourceCall `ConLeche.SetTheory.spair V inst #[point, payload]
    let value ← if count == 1 then pure payload else
      sourceCall `ConLeche.SetTheory.Tower.inj V inst #[mkNatLit ctor.index, payload]
    let source ← sourceCall `Semantic.Source.finiteCtorValue V inst
      #[mkNatLit count, mkNatLit ctor.index, mkNatLit ctor.propositions.size]
    values := values.push (← checkedDefinitionalView source value)
  let lists ← spec.constructors.mapM fun ctor => mkListLit (.sort .zero) ctor.propositions.toList
  let nil ← mkListLit (.sort .zero) []
  let listType ← inferType nil
  let premises ← withLocalDeclD `constructorIndex (mkConst ``Nat) fun index => do
    let mut body := nil
    for j in (List.range count).reverse do
      let condition ← mkEq index (mkNatLit j)
      let decision ← mkAppM ``Nat.decEq #[index, mkNatLit j]
      body ← mkAppOptM ``ite #[some listType, some condition, some decision, some lists[j]!, some body]
    mkLambdaFVars #[index] body
  let source ← sourceCall `Semantic.Source.finiteTypeCarrier V inst #[mkNatLit count, premises]
  let folded ← sourceCall `Semantic.Source.finiteFoldCarrier V inst #[mkNatLit count, premises]
  let mut lowering := empty
  for i in [:count] do
    let guard := spec.constructors[i]!.propositions.toList.foldr mkAnd (mkConst ``True)
    let decision ← mkAppM ``Classical.propDecidable #[guard]
    let singleton ← sourceCall `ConLeche.SetTheory.sing V inst #[values[i]!.lowering]
    let branch ← mkAppOptM ``ite #[some V, some guard, some decision, some singleton, some empty]
    lowering ← sourceCall `ConLeche.SetTheory.binUnion V inst #[lowering, branch]
  let foldedView ← checkedDefinitionalView folded lowering
  let factoryProof ← sourceCall `Semantic.Source.finiteTypeCarrier_eq_finiteFoldCarrier V inst
    #[mkNatLit count, premises]
  let equality ← mkEqTrans factoryProof foldedView.equality
  checkWithKernel equality
  return { spec, constructors := values, carrier := { source, lowering, equality } }

end Compiler
