import Compiler.Main

/-!
# Direct propositions and their source-defined values

Run with `lake env lean tests/PropBoundary.lean`. Setting
`LOWER_PROP_VALUE_EMIT=1` also emits the source dependencies and MM0 proofs.
The computed target statements below use `lC Prop`, `lC P`, and `lC hp`;
they do not substitute a separately specified representation.
-/

namespace ConLeche.SetTheory

theorem propValueIntro {V : Type} [SetTheory V] (P : Prop) (hp : P) :
    (pt : V) ∈ˢ truthVal P := pt_mem_truthVal hp

theorem propValueElim {V : Type} [SetTheory V] (P : Prop) (z : V)
    (hz : z ∈ˢ (truthVal P : V)) : P := of_mem_truthVal hz

theorem propValueTyping {V : Type} [SetTheory V] (P : Prop) :
    (truthVal P : V) ∈ˢ univZero := truthVal_mem_univZero P

theorem propValueEquality {V : Type} [SetTheory V] (P Q : Prop) :
    (P = Q) ↔ (truthVal P : V) = truthVal Q := by
  constructor
  · intro h
    exact truthVal_congr ⟨fun hp => h ▸ hp, fun hq => h.symm ▸ hq⟩
  · intro h
    apply propext
    constructor
    · intro hp
      exact of_mem_truthVal (h ▸ pt_mem_truthVal hp)
    · intro hq
      exact of_mem_truthVal (h.symm ▸ pt_mem_truthVal hq)

-- This is a source instance of the right type, but it is not definitionally
-- the ambient instance. No equality or model transport has been supplied.
noncomputable abbrev propValueOtherInstance {V : Type} (source : SetTheory V) : SetTheory V :=
  Classical.choice (show Nonempty (SetTheory V) from ⟨source⟩)

theorem propValueForeignValue {V : Type} [source : SetTheory V] :
    @pt V (propValueOtherInstance source) = @pt V (propValueOtherInstance source) := rfl

theorem propValueForeignMembership {V : Type} [source : SetTheory V] (a b : V)
    (h : @Mem V (propValueOtherInstance source) a b) :
    @Mem V (propValueOtherInstance source) a b := h

theorem propValueArbitraryUniverse {V : Type} [SetTheory V]
    (relation : V → V → Prop) (U : V) (h : IsTGUniverse relation U) :
    IsTGUniverse relation U := h

theorem propValueArbitraryEquinumerous {V : Type} [SetTheory V]
    (relation : V → V → Prop) (A B : V) (h : Equinumerous relation A B) :
    Equinumerous relation A B := h

theorem propValueNativeUniverse {V : Type} [source : SetTheory V]
    (U : V) (h : IsTGUniverse (@Mem V source) U) : IsTGUniverse (@Mem V source) U := h

theorem propValueNativeEquinumerous {V : Type} [source : SetTheory V]
    (A B : V) (h : Equinumerous (@Mem V source) A B) : Equinumerous (@Mem V source) A B := h

abbrev propValueTrueLT : LT Nat := ⟨fun _ _ => True⟩
abbrev propValueFalseLE : LE Nat := ⟨fun _ _ => False⟩
abbrev propValueSevenOfZero : OfNat Nat 0 := ⟨7⟩

theorem propValueCustomLt {V : Type} [SetTheory V] (a b : Nat) :
    @LT.lt Nat propValueTrueLT a b := True.intro

theorem propValueCustomLe {V : Type} [SetTheory V] (a b : Nat)
    (h : @LE.le Nat propValueFalseLE a b) : @LE.le Nat propValueFalseLE a b := h

theorem propValueDefaultLt {V : Type} [SetTheory V] (a b : Nat) (h : a < b) : a < b := h
theorem propValueDefaultLe {V : Type} [SetTheory V] (a b : Nat) (h : a ≤ b) : a ≤ b := h

theorem propValueCustomNumeral {V : Type} [SetTheory V] :
    @OfNat.ofNat Nat 0 propValueSevenOfZero = (7 : Nat) := rfl

-- Keep these binders inside conclusions: theorem parameters of type Prop
-- deliberately use the separate, direct formula-schema mode.
theorem propNestedForall {V : Type} [SetTheory V] :
    True ∧ (∀ P : Prop, P → P) := ⟨True.intro,fun _ hp => hp⟩

theorem propQuantifiedApply {V : Type} [SetTheory V] (P : Prop) (hp : P) :
    True ∧ ((∀ Q : Prop, Q → Q) → P) := ⟨True.intro,fun h => h P hp⟩

theorem propBoundApply {V : Type} [SetTheory V] :
    True ∧ (∀ P : Prop, (∀ Q : Prop, Q → Q) → P → P) :=
  ⟨True.intro,fun P h hp => h P hp⟩

theorem propExistsFormula {V : Type} [SetTheory V] (P : Prop) (hp : P) :
    True ∧ (∃ Q : Prop, Q ∧ (Q ↔ P)) := ⟨True.intro,⟨P,hp,Iff.rfl⟩⟩

theorem propExistsBound {V : Type} [SetTheory V] :
    True ∧ (∀ P : Prop, P → ∃ Q : Prop, Q ∧ (Q ↔ P)) :=
  ⟨True.intro,fun P hp => ⟨P,hp,Iff.rfl⟩⟩

theorem propExistsElim {V : Type} [SetTheory V] (R : Prop) :
    True ∧ ((∃ P : Prop, P ∧ (P → R)) → R) :=
  ⟨True.intro,fun h => Exists.elim h (fun _ hp => hp.2 hp.1)⟩

theorem propExistsRepack {V : Type} [SetTheory V] :
    True ∧ ((∃ P : Prop, P) → ∃ Q : Prop, Q) :=
  ⟨True.intro,fun h => Exists.elim h (fun P hp => ⟨P,hp⟩)⟩

theorem propNestedMix {V : Type} [SetTheory V] :
    True ∧ (∀ P : Prop, ∃ Q : Prop, Q ↔ P) := ⟨True.intro,fun P => ⟨P,Iff.rfl⟩⟩

theorem propNestedValue {V : Type} [SetTheory V] :
    True ∧ (∀ P : Prop, (truthVal P : V) ∈ˢ univZero) :=
  ⟨True.intro,fun P => truthVal_mem_univZero P⟩

theorem propApplyValue {V : Type} [SetTheory V] (P : Prop) :
    True ∧ ((∀ Q : Prop, (truthVal Q : V) ∈ˢ univZero) →
      (truthVal P : V) ∈ˢ univZero) := ⟨True.intro,fun h => h P⟩

theorem propChoiceSpec {V : Type} [SetTheory V] (h : ∃ P : Prop, P) :
    True ∧ Classical.choose h := ⟨True.intro,Classical.choose_spec h⟩

theorem propChoiceApply {V : Type} [SetTheory V] (h : ∃ P : Prop, P) :
    True ∧ ((∀ Q : Prop, Q → Q) → Classical.choose h) :=
  ⟨True.intro,fun all => all (Classical.choose h) (Classical.choose_spec h)⟩

theorem propChoiceRepack {V : Type} [SetTheory V] (h : ∃ P : Prop, P) :
    True ∧ (∃ Q : Prop, Q) := ⟨True.intro,⟨Classical.choose h,Classical.choose_spec h⟩⟩

theorem propChoiceValue {V : Type} [SetTheory V] (h : ∃ P : Prop, P) :
    True ∧ ((∀ Q : Prop, (truthVal Q : V) ∈ˢ univZero) →
      (truthVal (Classical.choose h) : V) ∈ˢ univZero) :=
  ⟨True.intro,fun all => all (Classical.choose h)⟩

end ConLeche.SetTheory

namespace Compiler.PropBoundary

open Lean Meta

def roots : Array Name := #[`ConLeche.SetTheory.propValueIntro,
  `ConLeche.SetTheory.propValueElim, `ConLeche.SetTheory.propValueTyping,
  `ConLeche.SetTheory.propValueEquality]

def nativeRoots : Array Name := #[`ConLeche.SetTheory.propValueNativeUniverse,
  `ConLeche.SetTheory.propValueNativeEquinumerous,
  `ConLeche.SetTheory.propValueDefaultLt, `ConLeche.SetTheory.propValueDefaultLe,
  `ConLeche.SetTheory.propValueCustomNumeral]

def quantifiedRoots : Array Name := #[`ConLeche.SetTheory.propNestedForall,
  `ConLeche.SetTheory.propQuantifiedApply, `ConLeche.SetTheory.propBoundApply,
  `ConLeche.SetTheory.propExistsFormula, `ConLeche.SetTheory.propExistsBound,
  `ConLeche.SetTheory.propExistsElim, `ConLeche.SetTheory.propExistsRepack,
  `ConLeche.SetTheory.propNestedMix, `ConLeche.SetTheory.propNestedValue,
  `ConLeche.SetTheory.propApplyValue]

def choiceRoots : Array Name := #[`ConLeche.SetTheory.propChoiceSpec,
  `ConLeche.SetTheory.propChoiceApply, `ConLeche.SetTheory.propChoiceRepack,
  `ConLeche.SetTheory.propChoiceValue]

/-- Inspect the actual generated syntax, distinguishing guarded object-level
Prop quantifiers from Nat quantifiers or formula-schema parameters. -/
partial def hasPropValueBinder (statement : M) : PM Bool := do
  match statement with
  | .app "al" [.var p,.app "im" [guard,body]]
  | .app "ex" [.var p,.app "an" [guard,body]] =>
    if guard == (← propGuard (cv p)) && body.vars.contains p then return true
  | _ => pure ()
  match statement with
  | .var _ => return false
  | .app _ args => args.anyM hasPropValueBinder

def checkQuantifiedStatement (name : Name) : MetaM Unit := do
  let info ← getConstInfo name
  forallTelescope info.type fun xs body => do
    let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
      let statement ← lP body
      unless ← hasPropValueBinder statement do
        throwError "missing object-level proposition guard in {name}: {statement}"
    (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[] }).run' 0

/-- Require the intended guard, rather than accepting any unrelated failure. -/
def expectRejected (label fragment : String) (action : PM M) : PM Unit := do
  let rejection ← try
      let _ ← action
      pure none
    catch ex => pure (some (← ex.toMessageData.toString))
  let some message := rejection | throwError "source model boundary accepted {label}"
  unless (message.splitOn fragment).length > 1 do
    throwError "wrong rejection for {label}: {message}"

/-- Exercise the actual expression entry points with two independent source
instances, a second domain, and an arbitrary relation. Positive calls run
first, so an already registered definition must not bypass the guards. -/
def checkModelExpressions : MetaM Unit := do
  withLocalDeclsDND #[(`modelV,.sort (.succ .zero)), (`modelW,.sort (.succ .zero))] fun types => do
    let V := types[0]!; let W := types[1]!
    let theoryV := mkApp (mkConst `ConLeche.SetTheory [.zero]) V
    let theoryW := mkApp (mkConst `ConLeche.SetTheory [.zero]) W
    withLocalDeclsDND #[(`source,theoryV), (`other,theoryV), (`otherDomain,theoryW)] fun instances => do
      let source := instances[0]!; let other := instances[1]!; let otherDomain := instances[2]!
      let relationType ← mkArrow V (← mkArrow V (.sort .zero))
      withLocalDeclsDND #[(`a,V), (`b,V), (`w,W), (`relation,relationType)] fun values => do
        let a := values[0]!; let b := values[1]!; let w := values[2]!; let relation := values[3]!
        let currentMem ← mkAppOptM `ConLeche.SetTheory.Mem #[some V,some source]
        let otherMem ← mkAppOptM `ConLeche.SetTheory.Mem #[some V,some other]
        let wrongDomainMem ← mkAppOptM `ConLeche.SetTheory.Mem #[some W,some otherDomain]
        let tgExpr := fun dom mem x => mkApp3 (mkConst `ConLeche.IsTGUniverse [.zero]) dom mem x
        let equinumerous := fun dom mem x y => mkApp4 (mkConst `ConLeche.Equinumerous [.zero]) dom mem x y
        let currentPt ← mkAppOptM `ConLeche.SetTheory.pt #[some V,some source]
        let otherPt ← mkAppOptM `ConLeche.SetTheory.pt #[some V,some other]
        let wrongDomainPt ← mkAppOptM `ConLeche.SetTheory.pt #[some W,some otherDomain]
        let go : PM Unit := do
          let point ← lC currentPt
          unless point == (← lC (← mkAppOptM `ConLeche.SetTheory.pt
              #[some V,some (.letE `sourceAlias theoryV source (.bvar 0) false)])) do
            throwError "definitionally equal source instance was not preserved"
          let member ← lP (mkApp2 currentMem a b)
          unless member == wcel (← lC a) (← lC b) do throwError "exact source Mem changed"
          let tg ← lP (tgExpr V currentMem a)
          let eqn ← lP (equinumerous V currentMem a b)
          -- Eta-expansion does not create a different source relation.
          let memAlias := Expr.lam `x V (.lam `y V (mkApp2 currentMem (.bvar 1) (.bvar 0)) .default) .default
          unless tg == (← lP (tgExpr V memAlias a)) &&
              eqn == (← lP (equinumerous V memAlias a b)) do
            throwError "definitionally equal membership alias was not preserved"
          expectRejected "foreign pt" "unsupported source SetTheory instance" (lC otherPt)
          let foreignMember := mkApp2 otherMem a b
          expectRejected "foreign Mem" "unsupported source SetTheory instance" (lP foreignMember)
          expectRejected "foreign proposition value" "unsupported source SetTheory instance" (lC foreignMember)
          -- The generic value-type boundary rejects the foreign carrier before
          -- a source operation on that carrier can be interpreted.
          expectRejected "foreign-domain pt" "unsupported source value type" (lC wrongDomainPt)
          for (label,predicate) in [("IsTGUniverse",tgExpr V otherMem a),
              ("Equinumerous",equinumerous V otherMem a b),
              ("arbitrary IsTGUniverse",tgExpr V relation a),
              ("arbitrary Equinumerous",equinumerous V relation a b)] do
            expectRejected label "unsupported source membership relation" (lP predicate)
          expectRejected "foreign-domain native predicate" "unsupported source domain"
            (lP (tgExpr W wrongDomainMem w))
          expectRejected "arbitrary native proposition value" "unsupported source membership relation"
            (lC (tgExpr V relation a))
        (go { V, setTheory := some source, sets := [(a.fvarId!,"a"),(b.fvarId!,"b")], cache := ← IO.mkRef {}, aux := ← IO.mkRef #[] }).run' 0

/-- A Nat operand type or numeral descriptor alone does not designate the
source operation. Inspect actual production outputs, including a custom
OfNat Nat 0 whose kernel-computed value is seven. -/
def checkNatInstances : MetaM Unit := do
  withLocalDeclD `natBoundaryV (.sort (.succ .zero)) fun V => do
    let theory := mkApp (mkConst `ConLeche.SetTheory [.zero]) V
    withLocalDeclNoLocalInstanceUpdate `source .default theory fun source => do
      let nat := mkConst ``Nat
      let numeralType := mkApp2 (mkConst ``OfNat [.zero]) nat (mkNatLit 0)
      withLocalDeclsDND #[(`a,nat), (`b,nat)] fun operands => do
        let a := operands[0]!; let b := operands[1]!
        withLocalDeclNoLocalInstanceUpdate `opaqueNumeral .default numeralType fun opaqueNumeral => do
          let defaultLt ← mkAppOptM ``LT.lt #[some nat,none,some a,some b]
          let defaultLe ← mkAppOptM ``LE.le #[some nat,none,some a,some b]
          let customLt := mkApp4 (mkConst ``LT.lt [.zero]) nat
            (mkConst `ConLeche.SetTheory.propValueTrueLT) a b
          let customLe := mkApp4 (mkConst ``LE.le [.zero]) nat
            (mkConst `ConLeche.SetTheory.propValueFalseLE) a b
          unless (← isDefEq customLt (mkConst ``True)) &&
              (← isDefEq customLe (mkConst ``False)) do
            throwError "custom order fixtures lost their source meaning"
          let numeral := fun inst => mkApp3 (mkConst ``OfNat.ofNat [.zero]) nat (mkNatLit 0) inst
          let customNumeral := numeral (mkConst `ConLeche.SetTheory.propValueSevenOfZero)
          unless ← isDefEq customNumeral (mkNatLit 7) do
            throwError "custom numeral fixture no longer computes to seven"
          let defaultZero ← mkAppOptM ``OfNat.ofNat #[some nat,some (mkNatLit 0),none]
          let defaultSeven ← mkAppOptM ``OfNat.ofNat #[some nat,some (mkNatLit 7),none]
          let go : PM Unit := do
            let A ← lC a; let B ← lC b
            unless (← lP defaultLt) == wcel A B do throwError "canonical LT Nat regressed"
            unless (← lP defaultLe) == wo (wcel A B) (wceq A B) do
              throwError "canonical LE Nat regressed"
            expectRejected "custom LT Nat (always True)" "unsupported source order instance" (lP customLt)
            expectRejected "custom LE Nat (always False)" "unsupported source order instance" (lP customLe)
            let zero : M := .app "nzc" []
            let seven := (List.range 7).foldl (fun value _ => .app "nsc" [value]) zero
            unless (← lC defaultZero) == zero && (← lC defaultSeven) == seven do
              throwError "canonical OfNat Nat instances regressed"
            let actual ← lC customNumeral
            unless actual == seven && actual != zero && actual == (← lC (mkNatLit 7)) do
              throwError "custom OfNat Nat 0 was lowered from its descriptor instead of its value: {actual}"
            -- whnf exposes this unreduced field projection; it must not fall
            -- back to the numeral descriptor zero.
            expectRejected "opaque OfNat Nat 0" "unsupported projected operation: opaqueNumeral"
              (lC (numeral opaqueNumeral))
          (go { V, setTheory := some source, sets := [(a.fvarId!,"a"),(b.fvarId!,"b")], cache := ← IO.mkRef {}, aux := ← IO.mkRef #[] }).run' 0

def checkOfficialContexts : MetaM Unit := do
  for (name,fragment) in [(`ConLeche.SetTheory.propValueForeignValue,"unsupported source SetTheory instance"),
      (`ConLeche.SetTheory.propValueForeignMembership,"unsupported source SetTheory instance"),
      (`ConLeche.SetTheory.propValueArbitraryUniverse,"unsupported source membership relation"),
      (`ConLeche.SetTheory.propValueArbitraryEquinumerous,"unsupported source membership relation"),
      (`ConLeche.SetTheory.propValueCustomLt,"unsupported source order instance"),
      (`ConLeche.SetTheory.propValueCustomLe,"unsupported source order instance")] do
    for action in [lowerSchema name,lowerTheorem name] do
      let rejection ← try
          let _ ← action
          pure none
        catch ex => pure (some (← ex.toMessageData.toString))
      let some message := rejection | throwError "official context accepted {name}"
      unless (message.splitOn fragment).length > 1 do throwError "wrong rejection for {name}: {message}"
  for name in nativeRoots do
    let _ ← lowerSchema name
    let _ ← lowerTheorem name

/-- Construct the actual target from the production value-lowering entry point. -/
def computedTarget (index : Nat) (xs : Array Expr) : PM M := do
  match index with
  | 0 => return wcel (← lC xs[3]!) (← lC xs[2]!)
  | 1 =>
    let premise ← lP (← inferType xs[4]!)
    unless premise == wcel (← lC xs[3]!) (← lC xs[2]!) do
      throwError "membership premise does not use the computed proposition value"
    return ← lP xs[2]!
  | 2 => return wcel (← lC xs[2]!) (← lC (.sort .zero))
  | 3 => return wb (wb (← lP xs[2]!) (← lP xs[3]!)) (wceq (← lC xs[2]!) (← lC xs[3]!))
  | _ => throwError "unknown Prop boundary fixture"

/-- Reuse the source proof and production proof combinators at the computed
target. MM0 checks the resulting membership/typing/equality conclusions. -/
def lowerComputed (index : Nat) (name : Name) : MetaM String := do
  let .thmInfo info ← getConstInfo name | throwError "expected source theorem {name}"
  forallTelescope info.type fun xs body => do
    let base := mm0Name name ++ "_computed"
    let go : PM String := do
      introBinders (xs.extract 2 xs.size).toList #[] fun bs => do
        let target ← computedTarget index xs
        let sourceTarget ← lP body
        -- Check the production logical and value paths agree by a checked
        -- conversion, rather than accepting a textual resemblance.
        let _ ← eqv [] sourceTarget target
        let proof ← coerce (← lPf (mkAppN info.value xs).headBeta) target
        let (statement,proof) := wrapBinders bs target proof.pf
        let aux ← (← read).aux.get
        return String.join (aux.toList.map (· ++ "\n\n")) ++
          s!"theorem {base}{declBinders statement bs}:\n  $ {statement} $ =\n'(trud {proof});"
    (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[], auxBase := base }).run' 0

/-- An explicitly supplied, non-instance local must suffice; instance search
cannot silently choose a different source SetTheory instance. -/
def checkExplicitInstance : MetaM Unit := do
  withLocalDeclD `boundaryV (.sort (.succ .zero)) fun V => do
    let theory := mkApp (mkConst `ConLeche.SetTheory [.zero]) V
    withLocalDeclNoLocalInstanceUpdate `exactSourceInstance .default theory fun inst => do
      let synthesized ← try
          let _ ← synthInstance theory
          pure true
        catch _ => pure false
      if synthesized then throwError "explicit-instance probe unexpectedly has an ambient instance"
      withLocalDeclD `P (.sort .zero) fun P => do
        withLocalDeclD `hp P fun hp => do
          let go : PM Unit := do
            let sortValue ← lC (.sort .zero)
            let propValue ← lC P
            let proofValue ← lC hp
            for (name,args,actual) in [(`ConLeche.SetTheory.univZero,#[],sortValue),
                (`ConLeche.SetTheory.truthVal,#[P],propValue),
                (`ConLeche.SetTheory.pt,#[],proofValue)] do
              let explicit ← mkAppOptM name (#[some V,some inst] ++ args.map some)
              unless explicit.getAppArgs[1]! == inst do throwError "source instance changed"
              unless actual == (← lC explicit) do throwError "computed source value mismatch: {name}"
              unless (← defRegistry.get).byLean.contains name do
                throwError "source definition was not registered by ensureDef: {name}"
            unless (← lP P) == .var "P" do throwError "direct Prop became a class"
            let optionNat := mkApp (mkConst ``Option [.zero]) (mkConst ``Nat)
            let noneValue := mkApp (mkConst ``Option.none [.zero]) (mkConst ``Nat)
            let bad := mkApp2 (mkConst ``Eq.refl [.succ .zero]) optionNat noneValue
            let rejection ← try
                let _ ← lC bad
                pure none
              catch ex => pure (some (← ex.toMessageData.toString))
            let some message := rejection | throwError "unrepresented-data proof was erased to pt"
            unless (message.splitOn "unsupported").length > 1 do
              throwError "unexpected rejection of unsupported proof: {message}"
          (go { V, setTheory := some inst, schemas := [(P.fvarId!,"P",none)], cache := ← IO.mkRef {}, aux := ← IO.mkRef #[] }).run' 0

/-- Deep proposition variables retain their set value and cannot acquire
universe membership merely from being listed in propValues. -/
def checkBoundPropValue : MetaM Unit := do
  withLocalDeclD `valueV (.sort (.succ .zero)) fun V => do
    let theory := mkApp (mkConst `ConLeche.SetTheory [.zero]) V
    withLocalDeclNoLocalInstanceUpdate `source .default theory fun source => do
      withLocalDeclD `P (.sort .zero) fun P => do
        let go : PM Unit := do
          unless (← lC P) == cv "boundProp" do throwError "bound proposition lost its deep value"
          unless (← lP P) == (← propTruth (cv "boundProp")) do
            throwError "bound proposition lost its logical membership view"
          expectRejected "unguarded proposition value" "no recorded universe guard" do
            return (← propGuardPf P).stmt
          let guard ← propGuard (cv "boundProp")
          let proof ← withReader (fun c => { c with hyps := c.hyps.push (P.fvarId!,guard) }) (propGuardPf P)
          unless proof.stmt == guard do throwError "recorded proposition guard was not used"
         (go { V, setTheory := some source, propValues := [(P.fvarId!,"boundProp")], cache := ← IO.mkRef {}, aux := ← IO.mkRef #[] }).run' 0

/-- The selector is a native choice value, not a truthVal reconstructed from
its observation. Its typing must disappear when its existential proof does. -/
def checkChoiceValue : MetaM Unit := do
  let ci ← getConstInfo `ConLeche.SetTheory.propChoiceSpec
  forallTelescope ci.type fun xs _ => do
    let go : PM Unit := introBinders (xs.extract 2 xs.size).toList #[] fun _ => do
      let selected ← mkAppM ``Classical.choose #[xs[2]!]
      let C ← lC selected
      let .app "gch" [.app "ab" [.var p,.app "an" [guard,_]]] := C |
        throwError "selected Prop lost its native guarded gch: {C}"
      unless guard == (← propGuard (cv p)) do throwError "selected Prop lost its domain"
      let _ ← eqv [] (← lP selected) (← propTruth C)
      let typed ← propGuardPf selected
      let _ ← eqv [] typed.stmt (← propGuard C)
      withReader (fun c => { c with hyps := #[] }) do
        expectRejected "Prop choice without existential evidence" "unknown hypothesis" do
          return (← propGuardPf selected).stmt
      for (domain,fragment) in [(mkConst ``Bool,"unsupported choice witness type"),
          (mkApp (mkConst ``Option [.zero]) (mkConst ``Nat),"unsupported source value type"),
          (← mkArrow (mkConst ``Nat) (mkConst ``Nat),"unsupported choice witness type")] do
        let predicate ← withLocalDeclD `unsupportedWitness domain fun x =>
          mkLambdaFVars #[x] (mkConst ``True)
        let existsType ← mkAppM ``Exists #[predicate]
        withLocalDeclD `unsupportedExistence existsType fun h => do
          let unsupported ← mkAppM ``Classical.choose #[h]
          expectRejected "unsupported choice witness" fragment (lC unsupported)
    (go { V := xs[0]!, setTheory := some xs[1]!, cache := ← IO.mkRef {}, aux := ← IO.mkRef #[] }).run' 0

end Compiler.PropBoundary

open Lean Elab Command Compiler

run_cmd do
  let env ← getEnv
  let emit := (← liftIO (IO.getEnv "LOWER_PROP_VALUE_EMIT")) == some "1"
  let saved ← liftIO defRegistry.get
  let savedDummies ← liftIO defDummyCounter.get
  let savedNat ← liftIO natPreludeAvailable.get
  try
    liftIO (defRegistry.set {})
    liftIO (defDummyCounter.set 0)
    liftTermElabM PropBoundary.checkExplicitInstance
    liftTermElabM PropBoundary.checkModelExpressions
    liftTermElabM PropBoundary.checkNatInstances
    liftTermElabM PropBoundary.checkOfficialContexts
    liftTermElabM PropBoundary.checkBoundPropValue
    liftTermElabM PropBoundary.checkChoiceValue
    let mut boot : ProofSchedule := {}
    if emit then
      let (b,_) ← liftIO (emitNatBootstrap env)
      boot := b
      let (_,plan) := ((PropBoundary.roots ++ PropBoundary.nativeRoots ++ PropBoundary.quantifiedRoots ++ PropBoundary.choiceRoots).forM (scheduleProof env)).run boot
      for n in plan.order.extract boot.order.size plan.order.size do
        match ← liftIO (runThm env n) with
        | .error message => throwError "source dependency {n}: {message}"
        | .ok text =>
          for d in ← liftIO takePendingDefs do liftIO (IO.println d)
          liftIO (IO.println text)
    for n in PropBoundary.quantifiedRoots do
      let _ ← liftTermElabM (lowerSchema n)
      liftTermElabM (PropBoundary.checkQuantifiedStatement n)
      if !emit then
        match ← liftIO (runThm env n) with
        | .error message => throwError "quantified proposition theorem {n}: {message}"
        | .ok _ => pure ()
    if !emit then
      for n in PropBoundary.choiceRoots do
        match ← liftIO (runThm env n) with
        | .error message => throwError "selected proposition theorem {n}: {message}"
        | .ok _ => pure ()
    for i in [:PropBoundary.roots.size] do
      let n := PropBoundary.roots[i]!
      -- Exercise the official schema/theorem contexts, including their exact
      -- source instance, as well as the computed-target probe.
      let _ ← liftTermElabM (lowerSchema n)
      if !emit then
        match ← liftIO (runThm env n) with
        | .error message => throwError "source theorem {n}: {message}"
        | .ok _ => pure ()
      let text ← liftTermElabM (PropBoundary.lowerComputed i n)
      if emit then
        for d in ← liftIO takePendingDefs do liftIO (IO.println d)
        liftIO (IO.println text)
        liftIO (IO.println s!"-- COMPUTED {n}")
    liftIO (IO.println s!"-- Prop boundary: {PropBoundary.roots.size} computed targets; source definitions and exact instance exercised; unsupported proof rejected")
    liftIO (IO.println "-- Source model boundary: exact/defeq instances and native relations accepted; 10 model-expression negatives and 12 official-context negatives rejected")
    liftIO (IO.println "-- Nat source boundary: canonical LT/LE/OfNat accepted; custom LT/LE and opaque OfNat rejected; custom OfNat Nat 0 lowers to seven successors")
    liftIO (IO.println s!"-- Prop value quantifiers: {PropBoundary.quantifiedRoots.size} nested forall/exists fixtures; bound values preserved and missing guards rejected")
    liftIO (IO.println s!"-- Prop choices: {PropBoundary.choiceRoots.size} fixtures; native selected values, property, and existential-derived guards")
  finally
    liftIO (defRegistry.set saved)
    liftIO (defDummyCounter.set savedDummies)
    liftIO (natPreludeAvailable.set savedNat)
