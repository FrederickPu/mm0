import MM0.Sound

/-!
# Extending models

`Model.Of` only looks at the terms an environment uses. So a model can be
extended with meanings for new terms (new definitions, the next layer of a
library) without redoing the proof for the old part: if two models agree on
the terms of `E`, and the new one satisfies `Frame`, `Model.Of E` carries
over (`Model.Of.transfer`). Then only the new declarations need checking
(`Model.Of.append`).

* `termsBelow n e`: every term of `e` has id below `n` (computed, so it can
  be checked by `decide` on a concrete environment).
* `eval_transfer`: evaluation only reads the terms that occur.
* `Model.Of.transfer`, `Model.Of.append`.
-/

namespace MM0

universe u

variable {U : Type u} [Inhabited U]

/-! ## Which terms occur -/

mutual
/-- Every term of the expression has id below `n`. -/
def termsBelow (n : Nat) : SExpr → Bool
  | .var _ => true
  | .app t es => t < n && termsBelowList n es

def termsBelowList (n : Nat) : List SExpr → Bool
  | [] => true
  | e :: es => termsBelow n e && termsBelowList n es
end

theorem termsBelowList_mem {n : Nat} : ∀ {es : List SExpr}, termsBelowList n es = true →
    ∀ e ∈ es, termsBelow n e = true
  | [], _, e, he => by simp at he
  | e' :: es, h, e, he => by
    simp only [termsBelowList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact termsBelowList_mem h.2 e he

/-- Every expression of a declaration has terms below `n`, and so does the
declared term itself. -/
def Decl.termsBelow (n : Nat) : Decl → Bool
  | .sort _ _ => true
  | .term t _ _ => t < n
  | .defn t _ _ none => t < n
  | .defn t _ _ (some (_, v)) => t < n && MM0.termsBelow n v
  | .ax _ hs r | .thm _ hs r => termsBelowList n hs && MM0.termsBelow n r

/-! ## Transfer -/

/-- Two models agree on the terms below `n`, and on carriers and truth. -/
structure AgreeBelow (M M' : Model U) (n : Nat) : Prop where
  term : ∀ t, t < n → M.term t = M'.term t
  bnd : ∀ t, t < n → M.bnd t = M'.bnd t
  sorts : M.sorts = M'.sorts
  prov : M.prov = M'.prov

/-- Evaluation only reads the terms that occur. -/
theorem eval_transfer {M M' : Model U} {n : Nat} (h : AgreeBelow M M' n)
    (Γ : Ctx) (η : Nat → Nat) (G : Nat → (Nat → U) → U) :
    ∀ e : SExpr, termsBelow n e = true → e.eval M Γ η G = e.eval M' Γ η G
  | .var v, _ => by rw [eval_var, eval_var]
  | .app t es, he => by
    simp only [termsBelow, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval_app, eval_app, h.term t he.1, h.bnd t he.1]
    congr 1
    funext k
    split
    · rfl
    · simp only [List.getElem?_map]
      cases hk : es[k]? with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Option.getD_some]
        exact eval_transfer h Γ η G e (termsBelowList_mem he.2 e (List.mem_of_getElem? hk))
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hk)
  simp_wf; omega

theorem Good.transfer {M M' : Model U} {n : Nat} (h : AgreeBelow M M' n) {Γ η ρ} :
    Good M Γ η ρ ↔ Good M' Γ η ρ := by
  simp only [Good, h.sorts]

theorem Near.transfer {M M' : Model U} {n : Nat} (h : AgreeBelow M M' n) {Γ η ρ₀ ρ} :
    Near M Γ η ρ₀ ρ ↔ Near M' Γ η ρ₀ ρ := by
  simp only [Near, Good.transfer h]

theorem Model.Valid.transfer {M M' : Model U} {n : Nat} (h : AgreeBelow M M' n)
    {args : Ctx} {hs : List SExpr} {ret : SExpr}
    (hhs : termsBelowList n hs = true) (hret : termsBelow n ret = true)
    (hv : M.Valid args hs ret) : M'.Valid args hs ret := by
  intro η G N hI hS hB ρ₀ hg hH
  have := hv η G N hI hS hB ρ₀ ((Good.transfer h).2 hg) fun x hx ρ hρ => by
    rw [eval_transfer h _ _ _ x (termsBelowList_mem hhs x hx), h.prov]
    exact hH x hx ρ ((Near.transfer h).1 hρ)
  rwa [eval_transfer h _ _ _ ret hret, h.prov] at this

theorem Model.DefValid.transfer {M M' : Model U} {n : Nat} (h : AgreeBelow M M' n)
    {t : TermId} {args : Ctx} {ds : List SortId} {val : SExpr}
    (ht : t < n) (hval : termsBelow n val = true)
    (hv : M.DefValid t args ds val) : M'.DefValid t args ds val := by
  intro ν S η' G' h1 h2 h3 h4 h5
  rw [← h.term t ht, hv ν S η' G' h1 h2 h3 h4 h5, eval_transfer h _ _ _ val hval]

theorem Model.Agree.transfer {M M' : Model U} {n : Nat} (h : AgreeBelow M M' n) {E : Env}
    (hE : ∀ d ∈ E, d.termsBelow n = true) (ha : M.Agree E) : M'.Agree E := by
  intro t args r o ht k
  have hlt : t < n := by
    cases ht with
    | term hm => have := hE _ hm; simpa [Decl.termsBelow] using this
    | defn hm =>
      have := hE _ hm
      cases o with
      | none => simpa [Decl.termsBelow] using this
      | some p => simp [Decl.termsBelow] at this; exact this.1
  rw [← h.bnd t hlt]
  exact ha t args r o ht k

/-- **Transfer.** A model of `E` stays a model of `E` when replaced by one
that agrees with it on the terms `E` uses, provided the new one satisfies
`Frame`. -/
theorem Model.Of.transfer {M M' : Model U} {n : Nat} (h : AgreeBelow M M' n) {E : Env}
    (hE : ∀ d ∈ E, d.termsBelow n = true) (hM : M.Of E) (hF : M'.Frame) : M'.Of E where
  agree := hM.agree.transfer h hE
  frame := hF
  defs t args r ds val hd := by
    have := hE _ hd
    simp only [Decl.termsBelow, Bool.and_eq_true, decide_eq_true_eq] at this
    exact (hM.defs t args r ds val hd).transfer h this.1 this.2
  axioms args hs ret hd := by
    have := hE _ hd
    simp only [Decl.termsBelow, Bool.and_eq_true] at this
    exact (hM.axioms args hs ret hd).transfer h this.1 this.2

/-- **Append.** A model of `E` that also satisfies the new declarations' terms,
definitions and axioms is a model of `E ++ E₂`. -/
theorem Model.Of.append {M : Model U} {E E₂ : Env} (hM : M.Of E)
    (hagree : M.Agree E₂)
    (hdefs : ∀ t args r ds val, Decl.defn t args r (some (ds, val)) ∈ E₂ →
      M.DefValid t args ds val)
    (haxioms : ∀ args hs ret, Decl.ax args hs ret ∈ E₂ → M.Valid args hs ret) :
    M.Of (E ++ E₂) where
  agree t args r o ht k := by
    cases ht with
    | term hm =>
      rcases List.mem_append.1 hm with hm | hm
      · exact hM.agree t args r _ (.term hm) k
      · exact hagree t args r _ (.term hm) k
    | defn hm =>
      rcases List.mem_append.1 hm with hm | hm
      · exact hM.agree t args r o (.defn hm) k
      · exact hagree t args r o (.defn hm) k
  frame := hM.frame
  defs t args r ds val hd := by
    rcases List.mem_append.1 hd with hd | hd
    · exact hM.defs t args r ds val hd
    · exact hdefs t args r ds val hd
  axioms args hs ret hd := by
    rcases List.mem_append.1 hd with hd | hd
    · exact hM.axioms args hs ret hd
    · exact haxioms args hs ret hd

end MM0
