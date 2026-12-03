import Semantic.ModelSource

/-!
# The constant-functor base case of the source inductive construction

Flat, nonrecursive declarations with only independent proof fields specialize
the source's positive-level tuple towers and tagged sums. The finite union is
an evaluation-friendly view of those same carriers, not a different tagging
convention. The compiler consumes the checked view laws at each instantiation.
-/

namespace Semantic.Source

open ConLeche ConLeche.SetTheory
open Classical

universe u
variable {V : Type u} [SetTheory V]

def allProofs (ps : List Prop) : Prop := ps.foldr And True

noncomputable def proofTower : (ps : List Prop) → Tower.TeleS V ps.length
  | [] => .nil
  | p :: ps => .cons (truthVal p) (fun _ => proofTower ps)

noncomputable def proofPayload (n : Nat) : V :=
  Tower.mkTower (List.replicate n (pt : V))

noncomputable def finiteCtorValue (count index : Nat) (fields : Nat) : V :=
  if count = 1 then proofPayload fields else Tower.inj index (proofPayload fields)

noncomputable def finiteTypeCarrier (count : Nat) (premises : Nat → List Prop) : V :=
  if count = 1 then Tower.towerSet 1 (proofTower (premises 0))
  else Tower.sumSet 1 fun i =>
    if i < count then Tower.towerSet 1 (proofTower (premises i)) else empty

noncomputable def finiteFoldFrom (total : Nat) (premises : Nat → List Prop) : Nat → V
  | 0 => empty
  | n + 1 => binUnion (finiteFoldFrom total premises n)
      (if allProofs (premises n) then sing (finiteCtorValue total n (premises n).length) else empty)

noncomputable def finiteFoldCarrier (count : Nat) (premises : Nat → List Prop) : V :=
  finiteFoldFrom count premises count

/-- A proof-field telescope fits exactly the all-point list, guarded by all
of its actual source propositions. -/
theorem fitsS_proofTower_iff (ps : List Prop) (values : List V) :
    Tower.FitsS (proofTower ps) values ↔
      allProofs ps ∧ values = List.replicate ps.length (pt : V) := by
  induction ps generalizing values with
  | nil => cases values <;> simp [proofTower, Tower.FitsS, allProofs]
  | cons p ps ih =>
    cases values with
    | nil => simp [proofTower, Tower.FitsS, allProofs, List.replicate_succ]
    | cons a values =>
      change (a ∈ˢ truthVal p ∧ Tower.FitsS (proofTower ps) values) ↔
        (p ∧ allProofs ps) ∧ a :: values = pt :: List.replicate ps.length pt
      rw [mem_truthVal, ih]
      constructor
      · rintro ⟨⟨hp,ha⟩,hps,hvalues⟩
        refine ⟨⟨hp,hps⟩,?_⟩
        rw [ha,hvalues]
      · rintro ⟨⟨hp,hps⟩,hvalues⟩
        obtain ⟨ha,hvalues⟩ := List.cons.inj hvalues
        exact ⟨⟨hp,ha⟩,hps,hvalues⟩

/-- The actual positive-level tower has one possible payload; inhabitation
still requires every proof-field proposition. -/
theorem mem_proofTower {w : Nat} (hw : w ≠ 0) (ps : List Prop) {x : V} :
    x ∈ˢ Tower.towerSet w (proofTower ps) ↔
      allProofs ps ∧ x = proofPayload ps.length := by
  constructor
  · intro hx
    obtain ⟨hfit,heta⟩ := Tower.towerSet_elim hw (proofTower ps) hx
    obtain ⟨hps,hvalues⟩ := (fitsS_proofTower_iff ps _).mp hfit
    exact ⟨hps,heta.trans (congrArg Tower.mkTower hvalues)⟩
  · rintro ⟨hps,rfl⟩
    exact Tower.mkTower_mem hw ((fitsS_proofTower_iff ps _).mpr ⟨hps,rfl⟩)

/-- Source membership in a guarded singleton. -/
theorem mem_guardedSingleton (p : Prop) (value : V) {x : V} :
    x ∈ˢ (if p then sing value else empty) ↔ p ∧ x = value := by
  by_cases h : p <;> simp [h, mem_sing, not_mem_empty]

/-- A checked equality of source sets, including the empty-telescope case
whose payload terminator is the source empty set. -/
theorem proofTower_eq_guardedSingleton {w : Nat} (hw : w ≠ 0) (ps : List Prop) :
    Tower.towerSet w (proofTower (V := V) ps) =
      if allProofs ps then sing (proofPayload ps.length) else empty := by
  apply ConLeche.SetTheory.ext
  intro x
  rw [mem_proofTower hw, mem_guardedSingleton]

theorem mem_finiteFoldFrom (total : Nat) (premises : Nat → List Prop) (n : Nat) {x : V} :
    x ∈ˢ finiteFoldFrom total premises n ↔
      ∃ i, i < n ∧ allProofs (premises i) ∧
        x = finiteCtorValue total i (premises i).length := by
  induction n with
  | zero =>
    constructor
    · intro hx
      exact False.elim (not_mem_empty x hx)
    · rintro ⟨i,hi,_,_⟩
      exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rw [finiteFoldFrom, mem_binUnion, ih, mem_guardedSingleton]
    constructor
    · rintro (⟨i,hi,hps,hx⟩ | ⟨hps,hx⟩)
      · exact ⟨i,Nat.lt_succ_of_lt hi,hps,hx⟩
      · exact ⟨n,Nat.lt_succ_self n,hps,hx⟩
    · rintro ⟨i,hi,hps,hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i,hi,hps,hx⟩
      · exact Or.inr ⟨hps,hx⟩

theorem mem_finiteFoldCarrier (count : Nat) (premises : Nat → List Prop) {x : V} :
    x ∈ˢ finiteFoldCarrier count premises ↔
      ∃ i, i < count ∧ allProofs (premises i) ∧
        x = finiteCtorValue count i (premises i).length :=
  mem_finiteFoldFrom count premises count

/-- The same membership view holds for every positive source level. This is
the existing tower/sum template itself, with no new carrier definition. -/
theorem mem_finiteTypeTemplate {w : Nat} (hw : w ≠ 0)
    (count : Nat) (premises : Nat → List Prop) {x : V} :
    x ∈ˢ (if count = 1 then Tower.towerSet w (proofTower (premises 0))
      else Tower.sumSet w (fun i =>
        if i < count then Tower.towerSet w (proofTower (premises i)) else empty)) ↔
      ∃ i, i < count ∧ allProofs (premises i) ∧
        x = finiteCtorValue count i (premises i).length := by
  by_cases hc : count = 1
  · subst count
    rw [ite_eq_left rfl, mem_proofTower hw]
    constructor
    · rintro ⟨hps,hx⟩
      exact ⟨0,by omega,hps,by simpa [finiteCtorValue] using hx⟩
    · rintro ⟨i,hi,hps,hx⟩
      have hi0 : i = 0 := by omega
      subst i
      exact ⟨hps,by simpa [finiteCtorValue] using hx⟩
  · rw [ite_eq_right hc]
    constructor
    · intro hx
      obtain ⟨i,a,ha,hx⟩ := Tower.sumSet_elim hw hx
      by_cases hi : i < count
      · have member : a ∈ˢ Tower.towerSet w (proofTower (premises i)) := by
          simpa [hi] using ha
        obtain ⟨hps,ha⟩ := (mem_proofTower hw (premises i)).mp member
        exact ⟨i,hi,hps,by
          simpa [finiteCtorValue,hc] using hx.trans (congrArg (Tower.inj i) ha)⟩
      · have member : a ∈ˢ (empty : V) := by simpa [hi] using ha
        exact False.elim (not_mem_empty a member)
    · rintro ⟨i,hi,hps,hx⟩
      rw [hx,finiteCtorValue,ite_eq_right hc]
      apply Tower.inj_mem hw
      rw [ite_eq_left hi]
      exact (mem_proofTower hw (premises i)).mpr ⟨hps,rfl⟩

theorem mem_finiteTypeCarrier (count : Nat) (premises : Nat → List Prop) {x : V} :
    x ∈ˢ finiteTypeCarrier count premises ↔
      ∃ i, i < count ∧ allProofs (premises i) ∧
        x = finiteCtorValue count i (premises i).length := by
  exact mem_finiteTypeTemplate (w := 1) (by omega) count premises

/-- The evaluation-friendly finite fold is the actual source carrier. -/
theorem finiteTypeCarrier_eq_finiteFoldCarrier (count : Nat) (premises : Nat → List Prop) :
    finiteTypeCarrier (V := V) count premises = finiteFoldCarrier count premises := by
  apply ConLeche.SetTheory.ext
  intro x
  exact (mem_finiteTypeCarrier count premises).trans (mem_finiteFoldCarrier count premises).symm

theorem finiteTypeTemplate_eq_finiteFoldCarrier {w : Nat} (hw : w ≠ 0)
    (count : Nat) (premises : Nat → List Prop) :
    (if count = 1 then Tower.towerSet w (proofTower (V := V) (premises 0))
      else Tower.sumSet w (fun i =>
        if i < count then Tower.towerSet w (proofTower (premises i)) else empty)) =
      finiteFoldCarrier count premises := by
  apply ConLeche.SetTheory.ext
  intro x
  exact (mem_finiteTypeTemplate hw count premises).trans (mem_finiteFoldCarrier count premises).symm

theorem finiteCtorValue_mem {count i : Nat} {premises : Nat → List Prop}
    (hi : i < count) (hps : allProofs (premises i)) :
    finiteCtorValue (V := V) count i (premises i).length ∈ˢ finiteTypeCarrier count premises :=
  (mem_finiteTypeCarrier count premises).mpr ⟨i,hi,hps,rfl⟩

theorem proofPayload_zero : proofPayload (V := V) 0 = empty := rfl

theorem proofPayload_succ (n : Nat) :
    proofPayload (V := V) (n + 1) = spair pt (proofPayload n) := by
  simp [proofPayload, List.replicate_succ, Tower.mkTower]

theorem proofPayload_succ_ne_empty (n : Nat) : proofPayload (V := V) (n + 1) ≠ empty := by
  rw [proofPayload_succ, spair_eq_kpair]
  exact ne_empty_of_mem (mem_upair_left (sing pt) (upair pt (proofPayload n)))

theorem proofPayload_injective : Function.Injective (proofPayload (V := V)) := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ m => exact False.elim (proofPayload_succ_ne_empty m h.symm)
  | succ n ih =>
    intro m h
    cases m with
    | zero => exact False.elim (proofPayload_succ_ne_empty n h)
    | succ m =>
      have tail := congrArg ssnd h
      rw [proofPayload_succ, proofPayload_succ, ssnd_spair, ssnd_spair] at tail
      exact congrArg Nat.succ (ih tail)

theorem finiteCtorValue_inj {count i j fields fields' : Nat}
    (hi : i < count) (hj : j < count) :
    finiteCtorValue (V := V) count i fields = finiteCtorValue count j fields' ↔
      i = j ∧ fields = fields' := by
  by_cases hc : count = 1
  · constructor
    · intro h
      exact ⟨by omega,proofPayload_injective (by simpa [finiteCtorValue,hc] using h)⟩
    · rintro ⟨_,rfl⟩
      simp [finiteCtorValue,hc]
  · constructor
    · intro h
      have tagged := Tower.inj_inj (by simpa [finiteCtorValue,hc] using h)
      exact ⟨tagged.1,proofPayload_injective tagged.2⟩
    · rintro ⟨rfl,rfl⟩
      rfl

theorem proofPayload_proj {n i : Nat} (hi : i < n) :
    Tower.projS i (proofPayload (V := V) n) = pt := by
  unfold proofPayload
  rw [Tower.projS_mkTower i _ (by simpa using hi)]
  simp

theorem finiteCtorValue_tag {count : Nat} (hc : count ≠ 1) (i fields : Nat) :
    sfst (finiteCtorValue (V := V) count i fields) = vnat i := by
  simp [finiteCtorValue,hc,Tower.inj,sfst_spair]

theorem finiteCtorValue_payload {count : Nat} (hc : count ≠ 1) (i fields : Nat) :
    ssnd (finiteCtorValue (V := V) count i fields) = proofPayload fields := by
  simp [finiteCtorValue,hc,Tower.inj,ssnd_spair]

end Semantic.Source
