import Compiler.Basic

/-!
# Checked structural views of equation-compiler definitions

A source definition may implement ordinary Nat recursion using `brecOn`.
Recover its zero/successor equations from Lean's equation metadata, construct
a primitive recursor view, and kernel-check an equality to the original call.
This is a generic structural transformation, not a table of source names.
-/

namespace Compiler

open Lean Meta

structure SourceView where
  value : Expr
  equality : Expr

/-- Instantiate an actual source equation at the requested source call. Reject
equations requiring unresolved parameters or additional unproved hypotheses. -/
private def sourceEquationAt (equations : Array Name) (call : Expr)
    (position : Nat) : MetaM (Option (Expr × Expr × Bool)) := do
  for name in equations do
    let found ← withNewMCtxDepth do
      try
        let equation ← mkConstWithFreshMVarLevels name
        let (args, _, type) ← forallMetaTelescope (← inferType equation)
        let some (_, lhs, rhs) := type.eq? | return none
        unless lhs.getAppFn.constName? == call.getAppFn.constName? do return none
        let patterns := lhs.getAppArgs
        let values := call.getAppArgs
        unless patterns.size == values.size && position < patterns.size do return none
        let pattern ← whnf patterns[position]!
        let constructorPattern := pattern matches .lit (.natVal _)
          || pattern.isAppOf ``Nat.zero || pattern.isAppOf ``Nat.succ
        -- Match arguments, not their computed results: distinct calls can
        -- reduce to the same result without fixing the equation parameters.
        for (pattern,value) in patterns.zip values do
          unless ← isDefEq pattern value do return none
        let rhs ← instantiateMVars rhs
        let proof ← instantiateMVars (mkAppN equation args)
        if rhs.hasMVar || proof.hasMVar then return none
        return some (rhs.headBeta, proof, constructorPattern)
      catch _ => return none
    if found.isSome then return found
  return none

/-- Reify a structural definition on one of its Nat arguments. Only exact
predecessor calls with unchanged parameters may be replaced by the induction
value. Constructor-specialized equations also admit nonrecursive case splits;
an arbitrary alias is not wrapped in an artificial recursion. -/
private def sourceNatRecAt? (call : Expr) (equations : Array Name)
    (position : Nat) : MetaM (Option SourceView) := do
  let fn := call.getAppFn
  let .const name _ := fn | return none
  let args := call.getAppArgs
  let applyAt := fun n => mkAppN fn (args.set! position n)
  let some (seed, zeroProof, zeroCase) ← sourceEquationAt equations
    (applyAt (mkNatLit 0)) position | return none
  if seed.getUsedConstants.contains name then return none
  withLocalDeclD `index (mkConst ``Nat) fun index => do
    let predecessor := applyAt index
    let resultType ← inferType predecessor
    let some (body, stepProof, successorCase) ← sourceEquationAt equations
        (applyAt (mkApp (mkConst ``Nat.succ) index)) position | return none
    unless body.getUsedConstants.contains name || (zeroCase && successorCase) do return none
    withLocalDeclD `previous resultType fun previous => do
      let stepBody := body.replace fun e => if e == predecessor then some previous else none
      if stepBody.getUsedConstants.contains name then return none
      let step ← mkLambdaFVars #[index, previous] stepBody
      let motive ← mkLambdaFVars #[index] resultType
      let recAt ← mkAppOptM ``Nat.rec #[some motive, some seed, some step, some index]
      let proofMotive ← mkLambdaFVars #[index] (← mkEq predecessor recAt)
      let branch ← withLocalDeclD `ih (← mkEq predecessor recAt) fun ih => do
        let bodyFunction ← mkLambdaFVars #[previous] stepBody
        let congruence ← mkCongrArg bodyFunction ih
        mkLambdaFVars #[index, ih] (← mkEqTrans stepProof congruence)
      let equality ← mkAppOptM ``Nat.rec
        #[some proofMotive, some zeroProof, some branch, some args[position]!]
      let value ← mkAppOptM ``Nat.rec
        #[some motive, some seed, some step, some args[position]!]
      let equality ← instantiateMVars equality
      let value ← instantiateMVars value
      if equality.hasMVar || value.hasMVar then return none
      unless ← isDefEq (← inferType equality) (← mkEq call value) do return none
      checkWithKernel equality
      return some { value, equality }

def sourceNatRecView? (call : Expr) : MetaM (Option SourceView) := do
  let .const name _ := call.getAppFn | return none
  let some (.defnInfo _) := (← getEnv).find? name | return none
  let some equations ← getEqnsFor? name | return none
  let args := call.getAppArgs
  for position in (List.range args.size).reverse do
    if ← isDefEq (← inferType args[position]!) (mkConst ``Nat) then
      let view ← withNewMCtxDepth do
        try sourceNatRecAt? call equations position catch _ => pure none
      if view.isSome then return view
  return none

/-- Equation-compiler reductions can expose a projection of a private helper
instead of the source definition name. Recover a parent definition only when
the actual expression is definitionally equal to its fully instantiated call,
then reuse its kernel-checked structural view. No helper/source names are
hardcoded, and unresolved instance/proof parameters cause rejection. -/
def sourceNatProjectionView? (expression : Expr) : MetaM (Option SourceView) := withOptions (fun opts => opts.setBool `smartUnfolding false) do
  let mut tried : NameSet := {}
  for auxiliary in expression.getUsedConstants do
    let mut parent := auxiliary.getPrefix
    while !parent.isAnonymous do
      unless tried.contains parent do
        tried := tried.insert parent
        if let some (.defnInfo _) := (← getEnv).find? parent then
          let found ← withNewMCtxDepth do
            try
              let constant ← mkConstWithFreshMVarLevels parent
              let (args, _, _) ← forallMetaTelescope (← inferType constant)
              let candidate := mkAppN constant args
              -- Smart unfolding follows the source equations and can hide the
              -- compiled helper shape being matched. Kernel reduction exposes
              -- that shape; the resulting equality is checked below.
              unless ← isDefEq candidate expression do return none
              let candidate ← instantiateMVars candidate
              if candidate.hasMVar then return none
              let some view ← sourceNatRecView? candidate | return none
              let expected ← mkEq expression candidate
              let foldProof ← mkAppOptM ``id #[some expected, some (← mkEqRefl candidate)]
              checkWithKernel foldProof
              let equality ← mkEqTrans foldProof view.equality
              checkWithKernel equality
              return some { value := view.value, equality }
            catch _ => return none
          if found.isSome then return found
      parent := parent.getPrefix
  return none

/-- Eliminate statically known recursor/matcher applications without inventing
a runtime representation for their intermediate data. Check the source
definitional equality before handing the reduced result to normal lowering. -/
def sourceIotaView? (expression : Expr) : MetaM (Option SourceView) := do
  let some value ← reduceRecMatcher? expression | return none
  let value := headBetaNF value
  if value == expression then return none
  let expected ← mkEq expression value
  let equality ← mkAppOptM ``id #[some expected, some (← mkEqRefl value)]
  checkWithKernel equality
  return some { value, equality }

end Compiler
