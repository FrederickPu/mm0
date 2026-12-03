import Compiler.Main

/-! Conditional source-model contracts and their production proof lowering.
The emitted body uses recursion.mm1 and Main's actual proof bootstrap. -/

namespace ConLeche.SetTheory

theorem modelField_read {V : Type} [SetTheory V] (n : Nat) :
    (univChain n : V) ∈ˢ univChain n.succ := univChain_mem n

theorem modelField_tg {V : Type} [SetTheory V] (n : Nat) :
    IsTGUniverse (Mem (V := V)) (univChain n) := univChain_tg n

theorem modelField_cite {V : Type} [SetTheory V] (n : Nat) :
    (univChain n : V) ∈ˢ univChain n.succ := modelField_read n

noncomputable def modelCaptured {V : Type} [SetTheory V] (z : V) : V :=
  upair (univChain 0) z

theorem modelCaptured_mem {V : Type} [SetTheory V] (z : V) :
    (univChain 0 : V) ∈ˢ modelCaptured z := mem_upair.mpr (Or.inl rfl)

theorem modelGeneric {V : Type} [SetTheory V] (P : V → Prop)
    (all : ∀ x, P x) (n : Nat) : P (univChain n) := all _

theorem modelGeneric_cite {V : Type} [SetTheory V] (n : Nat) :
    (univChain n : V) = univChain n :=
  modelGeneric (fun x : V => x = x) (fun _ => rfl) n

theorem modelValue_reflexive {V : Type} [SetTheory V] :
    Semantic.Source.natFunctionValue (univChain (V := V)) =
      Semantic.Source.natFunctionValue (univChain (V := V)) := rfl

theorem modelGraph_apply {V : Type} [SetTheory V] (n : Nat) :
    app (Semantic.Source.natFunctionGraph (univChain (V := V))) (vnat n) = univChain n :=
  Semantic.Source.natFunctionGraph_apply _ n

noncomputable def modelNestedBeta {V : Type} [SetTheory V] (n : Nat) : V :=
  Nat.rec univZero (fun i (_previous : V) =>
    (fun f : Nat → V => (fun j : Nat => f j) i)
      (fun k : Nat => (fun l : Nat => univChain (l + 2)) k)) n

theorem modelNestedBeta_zero {V : Type} [SetTheory V] :
    (modelNestedBeta 0 : V) = univZero := rfl

theorem modelNestedBeta_step {V : Type} [SetTheory V] (n : Nat) :
    (modelNestedBeta n.succ : V) = univChain (n + 2) := rfl

noncomputable def modelFunctionAlias {V : Type} [SetTheory V] : Nat → V := modelNestedBeta

theorem modelFunctionAlias_zero {V : Type} [SetTheory V] :
    (modelFunctionAlias 0 : V) = univZero := rfl
theorem modelFunctionAlias_step {V : Type} [SetTheory V] (n : Nat) :
    (modelFunctionAlias n.succ : V) = univChain (n + 2) := rfl

end ConLeche.SetTheory

open Lean Meta Elab Command Compiler

-- Pin the raw structure-projection route as well as named projection constants.
run_cmd liftTermElabM do
  let ci ← getConstInfo `ConLeche.SetTheory.modelField_read
  let some law := (← getEnv).getProjectionFnInfo? `ConLeche.SetTheory.univChain_mem |
    throwError "missing actual source proof projection metadata"
  let value ← forallTelescope ci.type fun xs _ => do
    mkLambdaFVars xs (mkApp (.proj `ConLeche.SetTheory law.i xs[1]!) xs[2]!)
  checkWithKernel value
  addDecl (.thmDecl {
    name := `ConLeche.SetTheory.modelField_rawProjection,
    levelParams := ci.levelParams, type := ci.type, value})

run_cmd do
  let env ← getEnv
  let (boot,_) ← liftIO (emitNatBootstrap env)
  let roots := #[`ConLeche.SetTheory.univChain_mem_of_lt,
    `ConLeche.SetTheory.modelField_read, `ConLeche.SetTheory.modelField_tg,
    `ConLeche.SetTheory.modelField_cite, `ConLeche.SetTheory.modelCaptured_mem,
    `ConLeche.SetTheory.modelGeneric, `ConLeche.SetTheory.modelGeneric_cite,
    `ConLeche.SetTheory.modelValue_reflexive, `ConLeche.SetTheory.modelGraph_apply,
    `ConLeche.SetTheory.modelField_rawProjection,
    `ConLeche.SetTheory.modelNestedBeta_zero, `ConLeche.SetTheory.modelNestedBeta_step,
    `ConLeche.SetTheory.tg_zero, `ConLeche.SetTheory.tg_mem_tg,
    `ConLeche.SetTheory.tg_isTGUniverse, `ConLeche.SetTheory.univChain_one_mem_tg_succ,
    `ConLeche.SetTheory.tg_subset_succ, `ConLeche.SetTheory.omega_mem_tg_succ,
    `ConLeche.SetTheory.empty_mem_tg, `ConLeche.SetTheory.unitSet_mem_tg,
    `ConLeche.SetTheory.modelFunctionAlias_zero, `ConLeche.SetTheory.modelFunctionAlias_step,
    `ConLeche.SetTheory.univ_zero, `ConLeche.SetTheory.strictU_subset_univ,
    `ConLeche.SetTheory.mem_tg_of_mem_univ, `ConLeche.SetTheory.IsTy_of_mem_univ,
    `ConLeche.SetTheory.ne_pt_of_mem_univ, `ConLeche.SetTheory.mem_univ_of_mem_strictU,
    `ConLeche.SetTheory.omega_mem_univ_succ, `ConLeche.SetTheory.mem_univ_of_tg_strict,
    `ConLeche.SetTheory.tg_mono, `ConLeche.SetTheory.tyU_mono,
    `ConLeche.SetTheory.univ_mono, `ConLeche.SetTheory.univZero_mem_tg_succ,
    `ConLeche.SetTheory.strict_tyU, `ConLeche.SetTheory.strict_univ,
    `ConLeche.SetTheory.mem_univ_of_mem_univZero, `ConLeche.SetTheory.unitSet_mem_univ,
    `ConLeche.SetTheory.IsTy_univ, `ConLeche.SetTheory.univ_mem_univ,
    `ConLeche.SetTheory.sigma_mem_univ_tg, `ConLeche.SetTheory.sigma_mem_univ]
  let (_,plan) := (roots.forM (scheduleProof env)).run boot
  for name in plan.order.extract boot.order.size plan.order.size do
    match ← liftIO (runThm env name) with
    | .error message => throwError "model fixture {name}: {message}"
    | .ok text =>
      for definition in ← liftIO takePendingDefs do liftIO (IO.println definition)
      liftIO (IO.println text)
      liftIO (IO.println s!"-- OK {name}")
  liftTermElabM do
    let aliasInfo ← getConstInfo `ConLeche.SetTheory.modelFunctionAlias
    let some aliasBody := aliasInfo.value? | throwError "missing source function alias"
    let lambdaArity ← lambdaTelescope aliasBody fun xs _ => pure xs.size
    let piArity ← forallTelescope aliasInfo.type fun xs _ => pure xs.size
    unless lambdaArity < piArity do throwError "function-alias regression no longer has fewer lambdas than Pi binders"
    if (← defRegistry.get).byLean.contains aliasInfo.name then
      throwError "Nat-function alias was registered as a scalar local definition"
    let aliasStep ← getConstInfo `ConLeche.SetTheory.modelFunctionAlias_step
    forallTelescope aliasStep.type fun xs _ => do
      let go : PM Unit := withModelAssumptions aliasStep.name fun _ =>
        introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
          let aliasCall ← mkAppOptM aliasInfo.name #[some xs[0]!,some xs[1]!,some xs[2]!]
          let original ← mkAppOptM `ConLeche.SetTheory.modelNestedBeta
            #[some xs[0]!,some xs[1]!,some xs[2]!]
          let certificate ← mkAppOptM ``id #[some (← mkEq aliasCall original),some (← mkEqRefl original)]
          checkWithKernel (← mkLambdaFVars xs certificate)
          let _ ← eqv [] (← lC aliasCall) (← lC original)
      (go { V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[] }).run' 0
    liftM (IO.println "-- Source function alias: fewer lambdas than Pi binders; scalar equations retained")
    let betaInfo ← getConstInfo `ConLeche.SetTheory.modelNestedBeta_step
    forallTelescope betaInfo.type fun xs _ => do
      let go : PM Unit := withModelAssumptions betaInfo.name fun _ => do
        let call ← mkAppOptM `ConLeche.SetTheory.modelNestedBeta
          #[some xs[0]!,some xs[1]!,some xs[2]!]
        let some recursor ← deltaExpand? call | throwError "missing nested-beta source body"
        unless recursor.isAppOfArity ``Nat.rec 4 do throwError "fixture did not retain scalar Nat.rec"
        lambdaTelescope (← etaExpand recursor.getAppArgs[2]!) fun fields body => do
          unless fields.size == 2 do throwError "nested-beta source step has wrong arity"
          let normalized := headBetaNF body
          if body.headBeta.headBeta == normalized then
            throwError "nested-beta regression no longer requires fixed-point reduction"
          let equality ← mkAppOptM ``id #[some (← mkEq body normalized),some (← mkEqRefl normalized)]
          checkWithKernel (← mkLambdaFVars (xs ++ fields) equality)
          unless (← inferType normalized) == xs[0]! do throwError "nested-beta result ceased to be scalar V"
          let n ← freshP "betaIndex"; let previous ← freshP "betaPrevious"
          withReader (fun ctx => {ctx with sets := (fields[1]!.fvarId!,previous) ::
              (fields[0]!.fvarId!,n) :: ctx.sets}) do
            let _ ← eqv [] (← lC body) (← lC normalized)
      (go { V := xs[0]!,setTheory := some xs[1]!,cache := ← IO.mkRef {},aux := ← IO.mkRef #[] }).run' 0
    liftM (IO.println "-- Source nested-beta scalar step: fixed-point necessity and kernel equality checked")
    let ci ← getConstInfo `ConLeche.SetTheory.modelField_cite
    forallTelescope ci.type fun xs _ => do
      let go : PM Unit := withModelAssumptions ci.name fun model => do
        unless model.size == 2 do throwError "missing model graph/contract header"
        let ctx ← read
        let #[field] := ctx.modelFields | throwError "unexpected source model fields"
        for law in [field.applicationLaw,field.valueLaw,field.graphLaw] do
          checkWithKernel law
          if law.hasMVar then throwError "unresolved model source certificate"
        let graph ← lC field.sourceGraph
        unless graph == field.graph do throwError "source graph producer lost its explicit parameter"
        let value ← lC field.source
        let _ ← eqv [] value (← lC field.sourceValue)
        unless value != graph do
          throwError "first-class source field lost its lamV value"
        let some lam := (← defRegistry.get).byLean[`ConLeche.SetModel.lamV]? |
          throwError "first-class source field did not use actual source lamV"
        unless (match value with | .app name _ => name == lam.name | _ => false) do
          throwError "first-class field target is not source lamV: {value}"
        let some captured := (← defRegistry.get).byLean[`ConLeche.SetTheory.modelCaptured]? |
          throwError "captured definition did not use production ensureDef"
        unless captured.modelFields == #[field.spec.index] do
          throwError "definition lost its explicit model-field capture"
        let allowed := captured.params.toList.map (·.1) ++ binders captured.body
        unless captured.body.vars.all allowed.contains do
          throwError "definition has a free model parameter: {captured.body}"
        withLocalDeclD `other (← inferType xs[1]!) fun other => do
          let foreign ← mkAppOptM field.spec.projection #[some xs[0]!,some other,some xs[2]!]
          let rejected ← try
              let _ ← lC foreign
              pure false
            catch ex => pure (decide (((← ex.toMessageData.toString).splitOn "unsupported source SetTheory instance").length > 1))
          unless rejected do throwError "foreign model field was accepted"
          let some law := ctx.modelLaws[0]? | throwError "missing source model law"
          let foreignLaw ← mkAppOptM law.source.getAppFn.constName!
            #[some xs[0]!,some other,some xs[2]!]
          let rejected ← try
              let _ ← lPf foreignLaw
              pure false
            catch ex => pure (decide (((← ex.toMessageData.toString).splitOn "unsupported source SetTheory instance").length > 1))
          unless rejected do throwError "foreign model proof projection was accepted"
        let call ← mkAppOptM `ConLeche.SetTheory.modelField_read
          #[some xs[0]!,some xs[1]!,some xs[2]!]
        introBinders #[xs[2]!].toList #[] fun _ => do
          for (label,fragment,removeFields) in [("missing contracts","missing source model contract",false),
              ("missing fields","missing source model field",true)] do
            let rejected ← withReader (fun current => if removeFields then {current with modelFields := #[]}
                else {current with modelContracts := #[]}) do
              try
                let _ ← lPf call
                pure false
              catch ex => pure (decide (((← ex.toMessageData.toString).splitOn fragment).length > 1))
            unless rejected do throwError "citation accepted {label}"
          let some law := ctx.modelLaws[0]? | throwError "source model law metadata unavailable"
          let direct := mkApp law.source xs[2]!
          let rejected ← withReader (fun current => {current with hyps := current.hyps.filter (·.1 != law.hypothesis)}) do
            try
              let _ ← lPf direct
              pure false
            catch ex => pure (decide (((← ex.toMessageData.toString).splitOn "no recorded contract hypothesis").length > 1))
          unless rejected do throwError "source proof projection acquired an unrecorded model law"
      (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[] }).run' 0
  liftIO (IO.println "-- Source model boundary: conditional headers, source certificates, graph/value distinction, and missing/foreign contracts checked")
