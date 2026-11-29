import ConLeche.SetTheory.Derive.Pair
import ConLeche.SetTheory.Derive.Sep
import ConLeche.SetTheory.Derive.Choice
import ConLeche.SetTheory.Derive.Empty
import MM0Sanity.TGModel

/-!
# The assumption: con-leche's set theory plus Tarski–Grothendieck

`TGTheory V` is con-leche's own `ConLeche.SetTheory V`, field for field, plus
one axiom in con-leche's vocabulary: every set is a member of a Grothendieck
universe (`ConLeche.IsTGUniverse`). This is the whole assumption of the
lowering plan (Plan.md): con-leche's assumption (ZF⁻ with an ω-chain of
universes) strengthened to Tarski–Grothendieck, which is what lets
con-leche's `∀ V [SetTheory V]` theorems be applied to a set inside MM0.

`TGTheory.toTG` derives from it the `TG` structure the model of
`settheory/tg.mm0` needs (`MM0.TGModel`): set.mm's ZFC axioms in the form
`examples/set.mm0` states them, and `ax_groth`. So `tgModel_of` gives a model
of the trusted foundation from `TGTheory` alone, with nothing else assumed.

`eqnt_iff` and `tgu_iff` certify that its graph-based equinumerosity and
universe predicates have con-leche's function-based meanings. The reverse
direction extracts a total function from a graph, arbitrary off its domain.
-/

namespace MM0

open ConLeche ConLeche.SetTheory

universe u

/-- con-leche's set theory, plus: every set is a member of a Grothendieck
universe. -/
structure TGTheory (V : Type u) extends ConLeche.SetTheory V where
  groth : ∀ x : V, ∃ w, IsTGUniverse Mem w ∧ Mem x w

namespace TGTheory

variable {V : Type} [Inhabited V] (T : TGTheory V)

/-- Kuratowski pairs: `TGModel.kp` holds of a set exactly when it is
con-leche's `kpair`. -/
theorem kp_iff [SetTheory V] {a b p : V} :
    TGModel.kp SetTheory.Mem a b p ↔ p = kpair a b := by
  have hs : ∀ z, TGModel.sng SetTheory.Mem a z ↔ z = sing a := fun z =>
    ⟨fun h => SetTheory.ext fun w => by rw [h w, mem_sing], fun h w => by rw [h, mem_sing]⟩
  have hu : ∀ z, TGModel.upr SetTheory.Mem a b z ↔ z = upair a b := fun z =>
    ⟨fun h => SetTheory.ext fun w => by rw [h w, mem_upair], fun h w => by rw [h, mem_upair]⟩
  constructor
  · intro h
    exact SetTheory.ext fun z => by
      rw [h z, hs, hu, kpair, mem_upair]
  · intro h z
    rw [h, kpair, mem_upair, hs, hu]

/-- con-leche's `Equinumerous` (a bijection as a Lean function) gives the
set-level one of `tg.mm0` (a bijection as a set of pairs), by replacement. -/
theorem eqnt_of [SetTheory V] {y w : V} (h : Equinumerous SetTheory.Mem y w) :
    TGModel.eqnt SetTheory.Mem y w := by
  obtain ⟨f, hf, hinj, hsurj⟩ := h
  refine ⟨image (fun z => kpair z (f z)) y, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
    exact ⟨z, f z, hz, hf z hz, kp_iff.2 rfl⟩
  · intro z hz
    exact ⟨f z, kpair z (f z), mem_image.2 ⟨z, hz, rfl⟩, kp_iff.2 rfl⟩
  · intro z a a₂ p q hp hq h1 h2
    obtain ⟨z₁, -, rfl⟩ := mem_image.1 hp
    obtain ⟨z₂, -, rfl⟩ := mem_image.1 hq
    obtain ⟨e1, e2⟩ := kpair_inj (kp_iff.1 h1)
    obtain ⟨e3, e4⟩ := kpair_inj (kp_iff.1 h2)
    rw [← e2, ← e4, e1, e3]
  · intro z z₂ a p q hp hq h1 h2
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.1 hp
    obtain ⟨z₃, hz₃, rfl⟩ := mem_image.1 hq
    obtain ⟨e1, e2⟩ := kpair_inj (kp_iff.1 h1)
    obtain ⟨e3, e4⟩ := kpair_inj (kp_iff.1 h2)
    rw [← e1, ← e3]
    exact hinj z₁ z₃ hz₁ hz₃ (e2.trans e4.symm)
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := hsurj a ha
    exact ⟨z, kpair z (f z), mem_image.2 ⟨z, hz, rfl⟩, kp_iff.2 rfl⟩

/-- Total evaluation of a set of pairs, matching the lowering's
`gch {v | ∃ p, p ∈ F ∧ wkp z v p}`. An empty fibre still has an epsilon value. -/
noncomputable def graphEval [SetTheory V] (F z : V) : V :=
  Classical.epsilon fun a => ∃ p, p ∈ˢ F ∧ TGModel.kp SetTheory.Mem z a p

/-- On a nonempty fibre, the total evaluator returns a graph value. -/
theorem graphEval_spec [SetTheory V] {F z : V}
    (h : ∃ a, ∃ p, p ∈ˢ F ∧ TGModel.kp SetTheory.Mem z a p) :
    ∃ p, p ∈ˢ F ∧ TGModel.kp SetTheory.Mem z (graphEval F z) p :=
  Classical.epsilon_spec h

/-- A graph bijection gives a total Lean function. Its values outside the
domain are arbitrary; the bijection laws only constrain domain members. -/
theorem equinumerous_of_eqnt [SetTheory V] {y w : V}
    (h : TGModel.eqnt SetTheory.Mem y w) : Equinumerous SetTheory.Mem y w := by
  classical
  obtain ⟨F, hshape, htotal, hfun, hinj, hsurj⟩ := h
  let f : V → V := graphEval F
  have hf : ∀ z, z ∈ˢ y → ∃ p, p ∈ˢ F ∧ TGModel.kp SetTheory.Mem z (f z) p :=
    fun z hz => graphEval_spec (htotal z hz)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, hpair⟩ := hf z hz
    obtain ⟨z', a', _, ha', hpair'⟩ := hshape p hp
    have e := kpair_inj ((kp_iff.1 hpair).symm.trans (kp_iff.1 hpair'))
    exact e.2.symm ▸ ha'
  · intro z z' hz hz' heq
    obtain ⟨p, hp, hpair⟩ := hf z hz
    obtain ⟨q, hq, hpair'⟩ := hf z' hz'
    exact hinj z z' (f z) p q hp hq hpair (heq.symm ▸ hpair')
  · intro a ha
    obtain ⟨z, p, hp, hpair⟩ := hsurj a ha
    obtain ⟨z', a', hz', _, hpair'⟩ := hshape p hp
    have e := kpair_inj ((kp_iff.1 hpair).symm.trans (kp_iff.1 hpair'))
    have hz : z ∈ˢ y := e.1.symm ▸ hz'
    obtain ⟨q, hq, hqpair⟩ := hf z hz
    exact ⟨z, hz, hfun z (f z) a q p hq hp hqpair hpair⟩

/-- Semantic fidelity of the function-to-graph encoding of equinumerosity. -/
theorem eqnt_iff [SetTheory V] {y w : V} :
    TGModel.eqnt SetTheory.Mem y w ↔ Equinumerous SetTheory.Mem y w :=
  ⟨equinumerous_of_eqnt, eqnt_of⟩

/-- Semantic fidelity of `wtgu`: its graph-based fourth clause has exactly
con-leche's function-based meaning, and the other clauses only reorder binders. -/
theorem tgu_iff [SetTheory V] {U : V} :
    TGModel.tgu SetTheory.Mem U ↔ IsTGUniverse SetTheory.Mem U := by
  constructor
  · rintro ⟨ht, hs, hp, he⟩
    refine ⟨(fun y z hy hz => ht y hy z hz), (fun y z hy hz => hs y hy z hz), hp, ?_⟩
    intro y hy
    exact (he y hy).imp equinumerous_of_eqnt id
  · rintro ⟨ht, hs, hp, he⟩
    refine ⟨(fun y hy z hz => ht y z hy hz), (fun y hy z hz => hs y z hy hz), hp, ?_⟩
    intro y hy
    exact (he y hy).imp eqnt_of id

/-- **The bridge.** A `TGTheory` is a model of ZFC in which every set lies in
a Grothendieck universe, in the form the model of `tg.mm0` uses. -/
theorem toTG : TGModel.TG T.Mem := by
  letI : SetTheory V := T.toSetTheory
  show TGModel.TG SetTheory.Mem
  exact {
    ext := fun a b h => SetTheory.ext fun z => h z
    rep := fun P a h => by
      classical
      let f : V → V := fun y => if hy : ∃ z, P y z then Classical.choose hy else a
      refine ⟨sep (image f a) fun z => ∃ y, y ∈ˢ a ∧ P y z, fun z => ?_⟩
      rw [mem_sep]
      refine ⟨fun h => h.2, fun ⟨y, hy, hp⟩ => ⟨mem_image.2 ⟨y, hy, ?_⟩, y, hy, hp⟩⟩
      have hy' : ∃ z, P y z := ⟨z, hp⟩
      obtain ⟨x, hx⟩ := h y
      simp only [f, hy', dif_pos]
      rw [hx z hp, hx _ (Classical.choose_spec hy')]
    pow := fun a => ⟨power a, fun y hy => mem_power.2 hy⟩
    un := fun a => ⟨sUnion a, fun y ⟨z, h1, h2⟩ => mem_sUnion.2 ⟨z, h2, h1⟩⟩
    reg := fun a h => by
      obtain ⟨y, hy, hn⟩ := SetTheory.regularity a h
      exact ⟨y, hy, fun z hz ha => hn ⟨z, hz, ha⟩⟩
    inf := fun a => by
      obtain ⟨w, ⟨-, -, hpow, -⟩, ha⟩ := T.groth a
      refine ⟨w, ha, fun y hy => ?_⟩
      obtain ⟨p, hp, hsub⟩ := hpow y hy
      exact ⟨p, hsub y fun _ h => h, hp⟩
    ac := fun a => by
      classical
      -- pair each nonempty member `y` of `a` with its chosen element: `{y, schoice y}`
      refine ⟨image (fun y => upair y (schoice y)) (sep a fun y => ∃ z, z ∈ˢ y),
        fun y hy ⟨z, hz⟩ => ⟨schoice y, fun z' => ?_⟩⟩
      have hc : schoice y ∈ˢ y := schoice_mem hz
      constructor
      · rintro ⟨hz', w, hw, hyw, hzw⟩
        obtain ⟨y', hy', rfl⟩ := mem_image.1 hw
        obtain ⟨-, ⟨z₀, hz₀⟩⟩ := mem_sep.1 hy'
        have hc' : schoice y' ∈ˢ y' := schoice_mem hz₀
        rcases mem_upair.1 hyw with rfl | e
        · rcases mem_upair.1 hzw with rfl | e2
          · exact absurd hz' (not_mem_self _)
          · exact e2
        · -- `y` is the element chosen from `y'`, so `y ∈ y'`
          rw [← e] at hc'
          rcases mem_upair.1 hzw with rfl | e2
          · exact (no_two_cycle hc' hz').elim
          · rw [e2, ← e] at hz'; exact absurd hz' (not_mem_self _)
      · rintro rfl
        exact ⟨hc, upair y (schoice y), mem_image.2 ⟨y, mem_sep.2 ⟨hy, z, hz⟩, rfl⟩,
          mem_upair_left _ _, mem_upair_right _ _⟩
    groth := fun a => by
      obtain ⟨w, ⟨h1, h2, h3, h4⟩, ha⟩ := T.groth a
      refine ⟨w, ha, fun y hy z hz => h1 y z hy hz, fun y hy z hz => h2 y z hy hz, h3,
        fun y hy => ?_⟩
      rcases h4 y hy with h | h
      · exact .inl (eqnt_of h)
      · exact .inr h }

end TGTheory

/-- **A model of the trusted foundation from `TGTheory` alone**: in any
`TGTheory`, `settheory/tg.mm0` (as the parser produces it) has a model. -/
theorem tgModel_of {V : Type} [Inhabited V] (T : TGTheory V) :
    (TGModel.model T.Mem).Of tgEnv :=
  TGModel.model_of T.toTG

end MM0
