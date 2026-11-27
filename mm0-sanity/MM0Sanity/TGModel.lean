import MM0.Extend
import MM0Examples.SetModel
import MM0Sanity.TGEnv

/-!
# A model of Tarski–Grothendieck set theory (`settheory/tg.mm0`)

The trusted foundation of Plan.md is `settheory/tg.mm0`: ZFC
(`examples/set.mm0`) plus `ax_groth`, every set is a member of a Grothendieck
universe, with con-leche's definition of a universe. This file gives it a
model in any `TG` structure (a model of ZFC in which `ax_groth` holds), and
so, by `MM0.Env.Proof'.sound`, shows that everything provable from
`tg.mm0` is true there.

The ZFC part is not proved again: `MM0.SetModel.model_of` transfers to the
extended model (`MM0.Model.Of.transfer`), and only the six new definitions
and `ax_groth` are checked here (`MM0.Model.Of.append`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MM0.TGModel

open MM0 MM0.SetModel

variable {V : Type} [Inhabited V] (mem : V → V → Prop)

/-! ## The meanings of the new definitions -/

/-- `a ⊆ b`. -/
def sub (a b : V) : Prop := ∀ z, mem z a → mem z b
/-- `x = {a}`. -/
def sng (a x : V) : Prop := ∀ w, mem w x ↔ w = a
/-- `x = {a, b}`. -/
def upr (a b x : V) : Prop := ∀ w, mem w x ↔ w = a ∨ w = b
/-- `p = ⟨a, b⟩ = {{a}, {a, b}}`. -/
def kp (a b p : V) : Prop := ∀ z, mem z p ↔ (sng mem a z ∨ upr mem a b z)
/-- `y` and `u` are equinumerous, by a bijection given as a set of pairs. -/
def eqnt (y u : V) : Prop := ∃ F : V,
  (∀ p, mem p F → ∃ z, ∃ w, mem z y ∧ mem w u ∧ kp mem z w p) ∧
  (∀ z, mem z y → ∃ w, ∃ p, mem p F ∧ kp mem z w p) ∧
  (∀ z w w₂ p q, mem p F → mem q F → kp mem z w p → kp mem z w₂ q → w = w₂) ∧
  (∀ z z₂ w p q, mem p F → mem q F → kp mem z w p → kp mem z₂ w q → z = z₂) ∧
  (∀ w, mem w u → ∃ z, ∃ p, mem p F ∧ kp mem z w p)
/-- `u` is a Grothendieck universe (con-leche's `IsTGUniverse`). -/
def tgu (u : V) : Prop :=
  (∀ y, mem y u → ∀ z, mem z y → mem z u) ∧
  (∀ y, mem y u → ∀ z, sub mem z y → mem z u) ∧
  (∀ y, mem y u → ∃ p, mem p u ∧ ∀ z, sub mem z y → mem z p) ∧
  (∀ y, sub mem y u → eqnt mem y u ∨ mem y u)

/-- A model of Tarski–Grothendieck set theory: ZFC, and every set is a member
of a Grothendieck universe. -/
structure TG extends ZFC mem : Prop where
  groth : ∀ a : V, ∃ u, mem a u ∧ tgu mem u

/-- The meanings of the terms `tg.mm0` adds (ids 17 to 22). -/
def tgTerm : TermId → (Nat → Nat) → (Nat → (Nat → Val V) → Val V) → (Nat → Val V) → Val V
  | 17, _, S, ρ => .prop (sub mem (S 0 ρ).s (S 1 ρ).s)
  | 18, _, S, ρ => .prop (sng mem (S 0 ρ).s (S 1 ρ).s)
  | 19, _, S, ρ => .prop (upr mem (S 0 ρ).s (S 1 ρ).s (S 2 ρ).s)
  | 20, _, S, ρ => .prop (kp mem (S 0 ρ).s (S 1 ρ).s (S 2 ρ).s)
  | 21, _, S, ρ => .prop (eqnt mem (S 0 ρ).s (S 1 ρ).s)
  | 22, _, S, ρ => .prop (tgu mem (S 0 ρ).s)
  -- eps {x} ph: the members of a set satisfying `ph` (Lean's choice)
  | 23, ν, S, ρ => .cls fun z => mem z (Classical.epsilon fun a => (S 1 (upd ρ (ν 0) (.set a))).p)
  | _, _, _, _ => .junk

/-- The model: `SetModel.model` below id 17, the new meanings above. Of the new
terms only `eps` binds a variable (its first argument). -/
def model : Model (Val V) where
  term t := if t < 17 then SetModel.term mem t else tgTerm mem t
  bnd t := if t < 17 then SetModel.bnd t else fun k => t == 23 && k == 0
  sorts := SetModel.sorts
  sorts_nonempty := SetModel.sorts_nonempty
  prov v := v.p

theorem agreeBelow : AgreeBelow (SetModel.model mem) (model mem) 17 where
  term t ht := by simp [SetModel.model, model, ht]
  bnd t ht := by simp [SetModel.model, model, ht]
  sorts := rfl
  prov := rfl

/-! ## Frame and binders -/

variable {mem}

theorem model_frame : (model mem).Frame := by
  intro t ν S n hν hS
  by_cases ht : t < 17
  · have := SetModel.model_frame (mem := mem) t ν S n
      (by simpa [SetModel.model, model, ht] using hν) (by simpa [SetModel.model, model, ht] using hS)
    simpa [SetModel.model, model, ht] using this
  · intro ρ c
    have hS' : ∀ k, (model mem).bnd t k = false → ∀ ρ a, S k (upd ρ n a) = S k ρ := hS
    simp only [model, ht, if_false]
    match t, ht with
    | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ =>
      simp only [tgTerm, hS' 0 (by simp [model]), hS' 1 (by simp [model]), hS' 2 (by simp [model])]
    | 23, _ => simp only [tgTerm, Indep.upd₂ (hS 1 (by simp [model])) (hν 0 (by simp [model]))]
    | t + 24, _ => rfl

theorem model_agree_ext : (model mem).Agree (tgEnv.drop setEnv.length) := by
  intro t args r o ht k
  have key : ∀ d ∈ tgEnv.drop setEnv.length, ∀ t a, declArgs d = some (t, a) →
      ∀ k, (model mem).bnd t k = true ↔ ∃ s, a[k]? = some (Binder.bound s) := by
    simp only [tgEnv, setEnv, List.length_cons, List.length_nil, List.drop_succ_cons,
      List.drop_zero, List.forall_mem_cons, List.not_mem_nil, declArgs, false_imp_iff,
      implies_true, and_true]
    and_intros <;> intro t a h <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      intro k <;> rcases k with _ | _ | _ | k <;> simp [model]
  cases ht with
  | term h => exact key _ h t args rfl k
  | defn h => exact key _ h t args rfl k

/-! ## The new definitions and `ax_groth` -/

theorem dne {η' : Nat → Nat} {n L : Nat}
    (hd : ∀ i j, i < n → j < n → η' (L + i) = η' (L + j) → i = j)
    (i j : Nat) (hi : i < n := by decide) (hj : j < n := by decide) (h : i ≠ j := by decide) :
    η' (L + i) ≠ η' (L + j) := fun e => h (hd i j hi hj e)

set_option maxHeartbeats 4000000 in
theorem def_weqnt : (model mem).DefValid 21 [(.reg 1 []), (.reg 1 [])] [1, 1, 1, 1, 1, 1, 1] (.app 7 [(.var 2), (.app 3 [(.app 3 [(.app 3 [(.app 3 [(.app 6 [(.var 3), (.app 0 [(.app 9 [(.var 3), (.var 2)]), (.app 7 [(.var 5), (.app 7 [(.var 7), (.app 3 [(.app 3 [(.app 9 [(.var 5), (.var 0)]), (.app 9 [(.var 7), (.var 1)])]), (.app 20 [(.var 5), (.var 7), (.var 3)])])])])])]), (.app 6 [(.var 5), (.app 0 [(.app 9 [(.var 5), (.var 0)]), (.app 7 [(.var 7), (.app 7 [(.var 3), (.app 3 [(.app 9 [(.var 3), (.var 2)]), (.app 20 [(.var 5), (.var 7), (.var 3)])])])])])])]), (.app 6 [(.var 5), (.app 6 [(.var 7), (.app 6 [(.var 8), (.app 6 [(.var 3), (.app 6 [(.var 4), (.app 0 [(.app 9 [(.var 3), (.var 2)]), (.app 0 [(.app 9 [(.var 4), (.var 2)]), (.app 0 [(.app 20 [(.var 5), (.var 7), (.var 3)]), (.app 0 [(.app 20 [(.var 5), (.var 8), (.var 4)]), (.app 8 [(.var 7), (.var 8)])])])])])])])])])])]), (.app 6 [(.var 5), (.app 6 [(.var 6), (.app 6 [(.var 7), (.app 6 [(.var 3), (.app 6 [(.var 4), (.app 0 [(.app 9 [(.var 3), (.var 2)]), (.app 0 [(.app 9 [(.var 4), (.var 2)]), (.app 0 [(.app 20 [(.var 5), (.var 7), (.var 3)]), (.app 0 [(.app 20 [(.var 6), (.var 7), (.var 4)]), (.app 8 [(.var 5), (.var 6)])])])])])])])])])])]), (.app 6 [(.var 7), (.app 0 [(.app 9 [(.var 7), (.var 1)]), (.app 7 [(.var 5), (.app 7 [(.var 3), (.app 3 [(.app 9 [(.var 3), (.var 2)]), (.app 20 [(.var 5), (.var 7), (.var 3)])])])])])])])]) := by
  intro ν S η' G' hb hr hd hfresh hind
  have e0 := hr 0 1 [] rfl; have e1 := hr 1 1 [] rfl
  have hd' : ∀ i j, i < 7 → j < 7 → η' (2 + i) = η' (2 + j) → i = j := by simpa using hd
  have d01 := dne hd' 0 1; have d02 := dne hd' 0 2; have d03 := dne hd' 0 3; have d04 := dne hd' 0 4; have d05 := dne hd' 0 5; have d06 := dne hd' 0 6
  have d12 := dne hd' 1 2; have d13 := dne hd' 1 3; have d14 := dne hd' 1 4; have d15 := dne hd' 1 5; have d16 := dne hd' 1 6
  have d23 := dne hd' 2 3; have d24 := dne hd' 2 4; have d25 := dne hd' 2 5; have d26 := dne hd' 2 6
  have d34 := dne hd' 3 4; have d35 := dne hd' 3 5; have d36 := dne hd' 3 6
  have d45 := dne hd' 4 5; have d46 := dne hd' 4 6; have d56 := dne hd' 5 6
  clear hd'
  simp only [Nat.reduceAdd] at *
  funext ρ
  have hi : ∀ k i, k < 2 → i < 7 → Indep (S k) (η' (2 + i)) := fun k i hk h => by
    have := hind i k 1 [] (by simpa using h) (by match k, hk with | 0, _ => rfl | 1, _ => rfl)
    simpa using this
  let L := [η' 2, η' 3, η' 4, η' 5, η' 6, η' 7, η' 8]
  have hL : ∀ k, k < 2 → ∀ n ∈ L, Indep (S k) n := by
    intro k hk n hn
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hi k 0 hk (by decide) | exact hi k 1 hk (by decide) | exact hi k 2 hk (by decide)
      | exact hi k 3 hk (by decide) | exact hi k 4 hk (by decide) | exact hi k 5 hk (by decide)
      | exact hi k 6 hk (by decide)
  obtain ⟨A, hA⟩ : ∃ A, ∀ ρ', (∀ m, m ∉ [η' 2, η' 3, η' 4, η' 5, η' 6, η' 7, η' 8] → ρ' m = ρ m) →
      S 0 ρ' = A := ⟨S 0 ρ, fun ρ' h => Indep.agree (hL 0 (by decide)) ρ' ρ h⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ ρ', (∀ m, m ∉ [η' 2, η' 3, η' 4, η' 5, η' 6, η' 7, η' 8] → ρ' m = ρ m) →
      S 1 ρ' = B := ⟨S 1 ρ, fun ρ' h => Indep.agree (hL 1 (by decide)) ρ' ρ h⟩
  clear hL hi
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var, appendDummies, ← e0, ← e1]
  clear hb hr hd hfresh hind e0 e1
  simp (disch := upd_disch) only [hA, hB]
  simp [upd, eqnt, d01, d02, d03, d04, d05, d06, d12, d13, d14, d15, d16, d23, d24, d25, d26, d34,
    d35, d36, d45, d46, d56, Ne.symm d01, Ne.symm d02, Ne.symm d03, Ne.symm d04, Ne.symm d05,
    Ne.symm d06, Ne.symm d12, Ne.symm d13, Ne.symm d14, Ne.symm d15, Ne.symm d16, Ne.symm d23,
    Ne.symm d24, Ne.symm d25, Ne.symm d26, Ne.symm d34, Ne.symm d35, Ne.symm d36, Ne.symm d45,
    Ne.symm d46, Ne.symm d56, ← Classical.or_iff_not_imp_left]

theorem valid_ax_groth (hT : TG mem) : (model mem).Valid [(.bound 1), (.reg 1 [])] [] (.app 7 [(.var 0), (.app 3 [(.app 9 [(.var 1), (.var 0)]), (.app 22 [(.var 0)])])]) := by
  intro η G N hI hS hB ρ₀ hgood hH
  have hi : Indep (G 1) (η 0) := hS 1 1 [] 0 1 rfl rfl (by simp)
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var, Indep.upd hi]
  exact hT.groth _

theorem valid_ax_eps1 : (model mem).Valid [(.bound 1), (.bound 1), (.reg 0 [0])] [] (.app 7 [(.var 1), (.app 14 [(.app 15 [(.var 1)]), (.app 23 [(.var 0), (.var 2)])])]) := by
  intro η G N hI hS hB ρ₀ hgood hH
  have hi : Indep (G 2) (η 1) := hS 2 0 [0] 1 1 rfl rfl (by simp)
  have hne : η 0 ≠ η 1 := fun e => by simpa using hI 0 1 1 1 rfl rfl e
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var, Indep.upd₂ hi hne]
  exact ⟨_, fun _ => ⟨id, id⟩⟩

theorem valid_ax_eps2 (hT : TG mem) : (model mem).Valid [(.bound 1), (.reg 1 []), (.reg 0 [0])] [] (.app 0 [(.app 7 [(.var 0), (.var 2)]), (.app 0 [(.app 14 [(.app 15 [(.var 1)]), (.app 23 [(.var 0), (.var 2)])]), (.app 11 [(.var 1), (.var 0), (.var 2)])])]) := by
  intro η G N hI hS hB ρ₀ hgood hH
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var]
  intro x hx hext
  have e : ((G 1) ρ₀).s = Classical.epsilon fun x => ((G 2) (upd ρ₀ (η 0) (Val.set x))).p :=
    hT.ext _ _ fun a => ⟨(hext a).1, (hext a).2⟩
  rw [e]
  exact Classical.epsilon_spec (p := fun x => ((G 2) (upd ρ₀ (η 0) (Val.set x))).p) ⟨x, hx⟩

theorem valid_ax_eps3 : (model mem).Valid [(.bound 1), (.reg 0 [0]), (.reg 0 [0])] [] (.app 0 [(.app 6 [(.var 0), (.app 2 [(.var 1), (.var 2)])]), (.app 14 [(.app 23 [(.var 0), (.var 1)]), (.app 23 [(.var 0), (.var 2)])])]) := by
  intro η G N hI hS hB ρ₀ hgood hH
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var]
  intro h
  have e : (fun a => ((G 1) (upd ρ₀ (η 0) (Val.set a))).p) = fun a => ((G 2) (upd ρ₀ (η 0) (Val.set a))).p :=
    funext fun a => propext ⟨(h a).1, (h a).2⟩
  rw [e]
  exact fun _ => ⟨id, id⟩

theorem def_sss : (model mem).DefValid 17 [(.reg 1 []), (.reg 1 [])] [1] (.app 6 [(.var 2), (.app 0 [(.app 9 [(.var 2), (.var 0)]), (.app 9 [(.var 2), (.var 1)])])]) := by
  intro ν S η' G' hb hr hd hfresh hind
  have e0 := hr 0 1 [] rfl; have e1 := hr 1 1 [] rfl
  have hi0 : Indep (S 0) (η' 2) := hind 0 0 1 [] (by simp) rfl
  have hi1 : Indep (S 1) (η' 2) := hind 0 1 1 [] (by simp) rfl
  funext ρ
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var, appendDummies, ← e0, ← e1,
    Indep.upd hi0, Indep.upd hi1, sub]
theorem def_wsng : (model mem).DefValid 18 [(.reg 1 []), (.reg 1 [])] [1] (.app 6 [(.var 2), (.app 2 [(.app 9 [(.var 2), (.var 1)]), (.app 8 [(.var 2), (.var 0)])])]) := by
  intro ν S η' G' hb hr hd hfresh hind
  have e0 := hr 0 1 [] rfl; have e1 := hr 1 1 [] rfl
  have hi0 : Indep (S 0) (η' 2) := hind 0 0 1 [] (by simp) rfl
  have hi1 : Indep (S 1) (η' 2) := hind 0 1 1 [] (by simp) rfl
  funext ρ
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var, appendDummies, ← e0, ← e1,
    Indep.upd hi0, Indep.upd hi1, sng, iff_iff_implies_and_implies]

theorem def_wupr : (model mem).DefValid 19 [(.reg 1 []), (.reg 1 []), (.reg 1 [])] [1] (.app 6 [(.var 3), (.app 2 [(.app 9 [(.var 3), (.var 2)]), (.app 4 [(.app 8 [(.var 3), (.var 0)]), (.app 8 [(.var 3), (.var 1)])])])]) := by
  intro ν S η' G' hb hr hd hfresh hind
  have e0 := hr 0 1 [] rfl; have e1 := hr 1 1 [] rfl; have e2 := hr 2 1 [] rfl
  have hi0 : Indep (S 0) (η' 3) := hind 0 0 1 [] (by simp) rfl
  have hi1 : Indep (S 1) (η' 3) := hind 0 1 1 [] (by simp) rfl
  have hi2 : Indep (S 2) (η' 3) := hind 0 2 1 [] (by simp) rfl
  funext ρ
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var, appendDummies, ← e0, ← e1, ← e2,
    Indep.upd hi0, Indep.upd hi1, Indep.upd hi2, upr, iff_iff_implies_and_implies, ← Classical.or_iff_not_imp_left]

theorem def_wkp : (model mem).DefValid 20 [(.reg 1 []), (.reg 1 []), (.reg 1 [])] [1] (.app 6 [(.var 3), (.app 2 [(.app 9 [(.var 3), (.var 2)]), (.app 4 [(.app 18 [(.var 0), (.var 3)]), (.app 19 [(.var 0), (.var 1), (.var 3)])])])]) := by
  intro ν S η' G' hb hr hd hfresh hind
  have e0 := hr 0 1 [] rfl; have e1 := hr 1 1 [] rfl; have e2 := hr 2 1 [] rfl
  have hi0 : Indep (S 0) (η' 3) := hind 0 0 1 [] (by simp) rfl
  have hi1 : Indep (S 1) (η' 3) := hind 0 1 1 [] (by simp) rfl
  have hi2 : Indep (S 2) (η' 3) := hind 0 2 1 [] (by simp) rfl
  funext ρ
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var, appendDummies, ← e0, ← e1, ← e2,
    Indep.upd hi0, Indep.upd hi1, Indep.upd hi2, kp, iff_iff_implies_and_implies, ← Classical.or_iff_not_imp_left]

theorem def_wtgu : (model mem).DefValid 22 [(.reg 1 [])] [1, 1, 1] (.app 3 [(.app 3 [(.app 3 [(.app 6 [(.var 1), (.app 0 [(.app 9 [(.var 1), (.var 0)]), (.app 6 [(.var 2), (.app 0 [(.app 9 [(.var 2), (.var 1)]), (.app 9 [(.var 2), (.var 0)])])])])]), (.app 6 [(.var 1), (.app 0 [(.app 9 [(.var 1), (.var 0)]), (.app 6 [(.var 2), (.app 0 [(.app 17 [(.var 2), (.var 1)]), (.app 9 [(.var 2), (.var 0)])])])])])]), (.app 6 [(.var 1), (.app 0 [(.app 9 [(.var 1), (.var 0)]), (.app 7 [(.var 3), (.app 3 [(.app 9 [(.var 3), (.var 0)]), (.app 6 [(.var 2), (.app 0 [(.app 17 [(.var 2), (.var 1)]), (.app 9 [(.var 2), (.var 3)])])])])])])])]), (.app 6 [(.var 1), (.app 0 [(.app 17 [(.var 1), (.var 0)]), (.app 4 [(.app 21 [(.var 1), (.var 0)]), (.app 9 [(.var 1), (.var 0)])])])])]) := by
  intro ν S η' G' hb hr hd hfresh hind
  have e0 := hr 0 1 [] rfl
  have d01 := dne hd 0 1; have d02 := dne hd 0 2; have d12 := dne hd 1 2
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero] at d01 d02 d12
  funext ρ
  have hi : ∀ i, i < 3 → Indep (S 0) (η' (1 + i)) := fun i h => hind i 0 1 [] (by simpa using h) rfl
  obtain ⟨A, hA⟩ : ∃ A, ∀ ρ', (∀ m, m ∉ [η' 1, η' 2, η' 3] → ρ' m = ρ m) → S 0 ρ' = A :=
    ⟨S 0 ρ, fun ρ' h => Indep.agree (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hi 0 (by decide), hi 1 (by decide), hi 2 (by decide)⟩) ρ' ρ h⟩
  simp [TGModel.model, SetModel.term, tgTerm, SetModel.bnd, eval_app, eval_var, appendDummies, ← e0]
  simp (disch := upd_disch) only [hA]
  simp [upd, tgu, d01, d02, d12, Ne.symm d01, Ne.symm d02, Ne.symm d12,
    ← Classical.or_iff_not_imp_left]

/-! ## The model -/

/-- What `Model.Of` asks of each declaration. -/
def DeclValid (M : Model (Val V)) : Decl → Prop
  | .defn t a _ (some (ds, val)) => M.DefValid t a ds val
  | .ax a hs r => M.Valid a hs r
  | _ => True

theorem tgEnv_split : tgEnv = setEnv ++ tgEnv.drop setEnv.length := by decide

/-- **The model.** In any model of Tarski–Grothendieck set theory, this is a
model of the environment the parser produces from `settheory/tg.mm0`. -/
theorem model_of (hT : TG mem) : (model mem).Of tgEnv := by
  have hset : (model mem).Of setEnv :=
    (SetModel.model_of hT.toZFC).transfer (agreeBelow mem) (by decide) model_frame
  have key : ∀ d ∈ tgEnv.drop setEnv.length, DeclValid (model mem) d := by
    simp only [tgEnv, setEnv, List.length_cons, List.length_nil, List.drop_succ_cons,
      List.drop_zero, List.forall_mem_cons, List.not_mem_nil, DeclValid, false_imp_iff,
      implies_true, and_true]
    exact ⟨def_sss, def_wsng, def_wupr, def_wkp, def_weqnt, def_wtgu, valid_ax_groth hT, trivial, valid_ax_eps1, valid_ax_eps2 hT,
      valid_ax_eps3⟩
  rw [tgEnv_split]
  exact hset.append model_agree_ext (fun t a r ds val h => key _ h) (fun a hs r h => key _ h)

end MM0.TGModel
