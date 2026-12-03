import ConLeche.SetModel.Value
import ConLeche.SetModel.TaggedSum

/-!
# Source meanings of the emitted finite-trace recursion definitions

These predicates follow `nrval`, `nrfun`, `nrtrace`, and `nrc` in
`settheory/recursion.mm1`, including the empty value outside omega. The separate
sanity checks compare those actual bodies with these mathematical meanings.
The step is an ambient function, not a replacement for a represented function:
the connection to the latter uses the source's curried `app` operation.
-/

namespace Semantic.Source

open ConLeche ConLeche.SetTheory

universe u v

variable {V : Type u} [SetTheory V]

def TraceValue (G k v : V) : Prop :=
  ∃ p, p ∈ˢ G ∧ p = kpair k v

def TraceFunction (N G : V) : Prop :=
  ((∀ p, p ∈ˢ G → ∃ k a, k ∈ˢ vsucc N ∧ p = kpair k a) ∧
  (∀ k, k ∈ˢ vsucc N → ∃ a, TraceValue G k a)) ∧
  (∀ k a b, TraceValue G k a → TraceValue G k b → a = b)

def FiniteTrace (F : V → V → V) (Z N G : V) : Prop :=
  (TraceFunction N G ∧
    ∃ z v, (z = empty ∧ v = Z) ∧ TraceValue G z v) ∧
  ∀ k, k ∈ˢ N → ∀ a b s,
    s = vsucc k → TraceValue G k a → TraceValue G s b → b = F k a

noncomputable def traceRec (F : V → V → V) (Z C : V) : V := by
  classical
  letI : Nonempty V := ⟨empty⟩
  exact if C ∈ˢ (omega : V) then
    Classical.epsilon fun v => ∃ N, N = C ∧ ∃ G, FiniteTrace F Z N G ∧ TraceValue G N v
  else empty

noncomputable def traceIter (F : V → V → V) (Z : V) : Nat → V
  | 0 => Z
  | n + 1 => F (vnat n) (traceIter F Z n)

/-- An inverse on the image of a source value encoding. The fallback only
supplies totality away from that image; it does not change the source carrier. -/
noncomputable def decodeValue {α : Sort v} (encode : α → V) (fallback : α) (value : V) : α := by
  classical
  exact if h : ∃ a, encode a = value then Classical.choose h else fallback

/-- Lift a native step using the exact source natural-fibre operation. -/
noncomputable def encodedNatStep {α : Sort v} (encode : α → V) (fallback : α)
    (step : Nat → α → α) (index previous : V) : V :=
  Tower.natFibre (fun n => encode (step n (decodeValue encode fallback previous))) index

/-- The constant motive and curried minor premise are actual source values,
including the source's point and empty-domain abstraction regimes. -/
noncomputable def encodedNatMotive (carrier : V) : V :=
  ConLeche.SetModel.lamV omega (fun _ => carrier)

noncomputable def encodedNatStepValue {α : Sort v} (carrier : V) (encode : α → V)
    (fallback : α) (step : Nat → α → α) : V :=
  ConLeche.SetModel.lamV omega (fun index =>
    ConLeche.SetModel.lamV carrier (encodedNatStep encode fallback step index))

end Semantic.Source

namespace Semantic.Source

open ConLeche ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-- The members of a finite ordinal are precisely its smaller numerals. -/
theorem mem_vnat_iff {k : V} {n : Nat} :
    k ∈ˢ vnat n ↔ ∃ i, i < n ∧ k = vnat i := by
  induction n with
  | zero =>
    constructor
    · intro hk
      exact False.elim (not_mem_empty k hk)
    · rintro ⟨i, hi, _⟩
      exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    change k ∈ˢ vsucc (vnat n) ↔ _
    rw [mem_vsucc, ih]
    constructor
    · rintro (⟨i, hi, hki⟩ | hkn)
      · exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), hki⟩
      · exact ⟨n, Nat.lt_succ_self n, hkn⟩
    · rintro ⟨i, hi, hki⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i, hi, hki⟩
      · exact Or.inr hki

/-- Trace values are actual Kuratowski-pair positions in the source graph. -/
theorem traceValue_graph_iff {f : V → V} {D k a : V} :
    TraceValue (graph f D) k a ↔ k ∈ˢ D ∧ a = f k := by
  constructor
  · rintro ⟨p, hp, hpa⟩
    obtain ⟨x, hx, hpx⟩ := mem_graph.mp hp
    obtain ⟨rfl, hvalue⟩ := kpair_inj (hpx.symm.trans hpa)
    exact ⟨hx, hvalue.symm⟩
  · rintro ⟨hk, rfl⟩
    exact ⟨kpair k (f k), mem_graph.mpr ⟨k, hk, rfl⟩, rfl⟩

theorem traceFunction_graph (f : V → V) (N : V) :
    TraceFunction N (graph f (vsucc N)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨k, hk, hpk⟩ := mem_graph.mp hp
    exact ⟨k, f k, hk, hpk⟩
  · intro k hk
    exact ⟨f k, traceValue_graph_iff.mpr ⟨hk, rfl⟩⟩
  · intro k a b ha hb
    exact (traceValue_graph_iff.mp ha).2.trans (traceValue_graph_iff.mp hb).2.symm

/-- The source graph of the lifted native iteration is a finite trace. -/
theorem finiteTrace_graph (F : V → V → V) (Z : V) (n : Nat) :
    FiniteTrace F Z (vnat n)
      (graph (Tower.natFibre (traceIter F Z)) (vsucc (vnat n))) := by
  refine ⟨⟨traceFunction_graph _ _, ⟨empty, Z, ⟨rfl, rfl⟩, ?_⟩⟩, ?_⟩
  · apply traceValue_graph_iff.mpr
    constructor
    · change (vnat 0 : V) ∈ˢ vnat (n + 1)
      exact vnat_mem_vnat_of_lt (Nat.zero_lt_succ n)
    · change Z = Tower.natFibre (traceIter F Z) (vnat 0)
      rw [Tower.natFibre_vnat]
      rfl
  · intro k hk a b s hs ha hb
    obtain ⟨i, _, rfl⟩ := mem_vnat_iff.mp hk
    have hva : a = traceIter F Z i :=
      (traceValue_graph_iff.mp ha).2.trans (Tower.natFibre_vnat _ i)
    have hvb : b = traceIter F Z (i + 1) := by
      have hv := (traceValue_graph_iff.mp hb).2
      rw [hs] at hv
      change b = Tower.natFibre (traceIter F Z) (vnat (i + 1)) at hv
      exact hv.trans (Tower.natFibre_vnat _ (i + 1))
    calc
      b = traceIter F Z (i + 1) := hvb
      _ = F (vnat i) (traceIter F Z i) := rfl
      _ = F (vnat i) a := congrArg (F (vnat i)) hva.symm

/-- Existence includes the endpoint value, with the actual source graph as
the witness, rather than a replacement finite-sequence representation. -/
theorem finiteTrace_exists (F : V → V → V) (Z : V) (n : Nat) :
    ∃ G, FiniteTrace F Z (vnat n) G ∧ TraceValue G (vnat n) (traceIter F Z n) := by
  refine ⟨graph (Tower.natFibre (traceIter F Z)) (vsucc (vnat n)), finiteTrace_graph F Z n, ?_⟩
  exact traceValue_graph_iff.mpr ⟨self_mem_vsucc _, (Tower.natFibre_vnat _ n).symm⟩

/-- Every trace position up to its endpoint has the native iteration's value. -/
theorem finiteTrace_value {F : V → V → V} {Z G : V} {n k : Nat} {a : V}
    (h : FiniteTrace F Z (vnat n) G) (hk : k ≤ n) (ha : TraceValue G (vnat k) a) :
    a = traceIter F Z k := by
  have values : ∀ k, k ≤ n → ∀ a, TraceValue G (vnat k) a → a = traceIter F Z k := by
    intro k
    induction k with
    | zero =>
      intro _ a ha
      obtain ⟨z, v, ⟨hz, hv⟩, hzero⟩ := h.1.2
      subst z
      subst v
      exact h.1.1.2 empty a Z ha hzero
    | succ k ih =>
      intro hk a ha
      have hkn : k < n := Nat.lt_of_succ_le hk
      have hkN : (vnat k : V) ∈ˢ vnat n := vnat_mem_vnat_of_lt hkn
      obtain ⟨previous, hp⟩ := h.1.1.1.2 (vnat k) (mem_vsucc.mpr (Or.inl hkN))
      have hv := h.2 (vnat k) hkN previous a (vnat (k + 1)) rfl hp ha
      change a = F (vnat k) (traceIter F Z k)
      exact hv.trans (congrArg (F (vnat k)) (ih (Nat.le_of_lt hkn) previous hp))
  exact values k hk a ha

theorem finiteTrace_endpoint_eq {F : V → V → V} {Z G a : V} {n : Nat}
    (h : FiniteTrace F Z (vnat n) G) (ha : TraceValue G (vnat n) a) :
    a = traceIter F Z n :=
  finiteTrace_value h (Nat.le_refl n) ha

theorem finiteTrace_endpoint_unique {F : V → V → V} {Z G H a b : V} {n : Nat}
    (hG : FiniteTrace F Z (vnat n) G) (hH : FiniteTrace F Z (vnat n) H)
    (ha : TraceValue G (vnat n) a) (hb : TraceValue H (vnat n) b) : a = b :=
  (finiteTrace_endpoint_eq hG ha).trans (finiteTrace_endpoint_eq hH hb).symm

theorem traceRec_vnat (F : V → V → V) (Z : V) (n : Nat) :
    traceRec F Z (vnat n) = traceIter F Z n := by
  classical
  unfold traceRec
  rw [ite_eq_left (vnat_mem_omega n)]
  have existsValue : ∃ v, ∃ N, N = vnat n ∧ ∃ G, FiniteTrace F Z N G ∧ TraceValue G N v := by
    obtain ⟨G, hG, hv⟩ := finiteTrace_exists F Z n
    exact ⟨traceIter F Z n, vnat n, rfl, G, hG, hv⟩
  obtain ⟨N, hN, G, hG, hv⟩ := Classical.epsilon_spec existsValue
  subst N
  exact finiteTrace_endpoint_eq hG hv

theorem traceRec_of_not_mem {F : V → V → V} {Z C : V} (hC : ¬ C ∈ˢ (omega : V)) :
    traceRec F Z C = empty := by
  classical
  unfold traceRec
  rw [ite_eq_right hC]

/-- Agreement of the actual curried source step on omega suffices. -/
theorem traceRec_eq_natrec_of_step (F : V → V → V) (Z s C : V)
    (hF : ∀ k, k ∈ˢ (omega : V) → ∀ a, F k a = app (app s k) a) :
    traceRec F Z C = natrec Z s C := by
  classical
  by_cases hC : C ∈ˢ (omega : V)
  · obtain ⟨n, rfl⟩ := mem_omega_iff.mp hC
    clear hC
    rw [traceRec_vnat, natrec_vnat]
    induction n with
    | zero => rfl
    | succ n ih =>
      change F (vnat n) (traceIter F Z n) = app (app s (vnat n)) (natIter Z s n)
      rw [hF _ (vnat_mem_omega n), ih]
  · rw [traceRec_of_not_mem hC]
    unfold natrec
    rw [dite_eq_right]
    rintro ⟨n, hn⟩
    exact hC (hn.symm ▸ vnat_mem_omega n)

theorem traceRec_eq_natrec (Z s C : V) :
    traceRec (fun k a => app (app s k) a) Z C = natrec Z s C :=
  traceRec_eq_natrec_of_step _ Z s C (fun _ _ _ => rfl)

/-- The complete represented application, under the source's genuine domain
premises, computes to the finite-trace definition. -/
theorem natRecV_app_traceRec {level : Nat} {M Z s C : V}
    (hM : M ∈ˢ ConLeche.SetModel.natMotiveSpace V level)
    (hZ : Z ∈ˢ app M natzero) (hs : s ∈ˢ ConLeche.SetModel.natStepSpace V M)
    (hC : C ∈ˢ (omega : V)) :
    app (app (app (app (ConLeche.SetModel.natRecV V level) M) Z) s) C =
      traceRec (fun k a => app (app s k) a) Z C :=
  (ConLeche.SetModel.natRecV_app V hM hZ hs hC).trans (traceRec_eq_natrec Z s C).symm

/-- Native V-valued recursion is the same trace recursion after lifting its
natural-indexed step by the exact source natFibre operation. -/
theorem natRecV_result_eq_traceRec (step : Nat → V → V) (Z : V) (n : Nat) :
    Nat.rec (motive := fun _ => V) Z step n =
      traceRec (fun k a => Tower.natFibre (fun j => step j a) k) Z (vnat n) := by
  rw [traceRec_vnat]
  induction n with
  | zero => rfl
  | succ n ih =>
    change step n (Nat.rec (motive := fun _ => V) Z step n) =
      Tower.natFibre (fun j => step j (traceIter _ Z n)) (vnat n)
    rw [Tower.natFibre_vnat, ih]

end Semantic.Source

namespace Semantic.Source

open ConLeche ConLeche.SetTheory

universe u v

variable {V : Type u} [SetTheory V]

omit [SetTheory V] in
/-- Decoding is a left inverse on the image of an injective encoding. -/
theorem decodeValue_encode {α : Sort v} (encode : α → V)
    (hinj : Function.Injective encode) (fallback a : α) :
    decodeValue encode fallback (encode a) = a := by
  classical
  unfold decodeValue
  rw [dite_eq_left ⟨a, rfl⟩]
  exact hinj (Classical.choose_spec (⟨a, rfl⟩ : ∃ b, encode b = encode a))

theorem encodedNatStep_vnat_encode {α : Sort v} (encode : α → V)
    (hinj : Function.Injective encode) (fallback : α) (step : Nat → α → α)
    (n : Nat) (a : α) :
    encodedNatStep encode fallback step (vnat n) (encode a) = encode (step n a) := by
  unfold encodedNatStep
  rw [Tower.natFibre_vnat, decodeValue_encode encode hinj]

/-- The native recursion follows the exact lifted step on encoded values. -/
theorem encodedNatRec_eq_traceRec {α : Sort v} (encode : α → V)
    (hinj : Function.Injective encode) (step : Nat → α → α) (Z : α) (n : Nat) :
    encode (Nat.rec (motive := fun _ => α) Z step n) =
      traceRec (encodedNatStep encode Z step) (encode Z) (vnat n) := by
  rw [traceRec_vnat]
  induction n with
  | zero => rfl
  | succ n ih =>
    change encode (step n (Nat.rec (motive := fun _ => α) Z step n)) =
      encodedNatStep encode Z step (vnat n) (traceIter (encodedNatStep encode Z step) (encode Z) n)
    rw [← ih, encodedNatStep_vnat_encode encode hinj]

theorem encodedNatMotive_app (carrier : V) {index : V} (hindex : index ∈ˢ (omega : V)) :
    app (encodedNatMotive carrier) index = carrier := by
  unfold encodedNatMotive
  exact ConLeche.SetModel.app_lamV hindex

theorem encodedNatMotive_mem {level : Nat} {carrier : V} (hcarrier : carrier ∈ˢ (univ level : V)) :
    encodedNatMotive carrier ∈ˢ ConLeche.SetModel.natMotiveSpace V level := by
  exact ConLeche.SetModel.lamV_mem (fun _ _ => hcarrier) (fun _ _ => IsTy_univ level)

/-- The lifted step is carrier-valued even on non-image arguments: decoding
uses its genuine source fallback, and every encoded value is in the carrier. -/
theorem encodedNatStep_mem {α : Sort v} {carrier : V} (encode : α → V)
    (fallback : α) (step : Nat → α → α) (hencode : ∀ a, encode a ∈ˢ carrier)
    {index : V} (hindex : index ∈ˢ (omega : V)) (previous : V) :
    encodedNatStep encode fallback step index previous ∈ˢ carrier := by
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hindex
  unfold encodedNatStep
  rw [Tower.natFibre_vnat]
  exact hencode _

theorem encodedNatSeed_mem {α : Sort v} {carrier : V} (encode : α → V) (Z : α)
    (hencode : ∀ a, encode a ∈ˢ carrier) :
    encode Z ∈ˢ app (encodedNatMotive carrier) natzero := by
  rw [encodedNatMotive_app carrier natzero_mem]
  exact hencode Z

/-- Both abstractions remain the actual lamV values; the fibre premises use
the actual carrier's source universe membership. -/
theorem encodedNatStepValue_mem {α : Sort v} {level : Nat} {carrier : V}
    (encode : α → V) (fallback : α) (step : Nat → α → α)
    (hcarrier : carrier ∈ˢ (univ level : V)) (hencode : ∀ a, encode a ∈ˢ carrier) :
    encodedNatStepValue carrier encode fallback step ∈ˢ
      ConLeche.SetModel.natStepSpace V (encodedNatMotive carrier) := by
  unfold encodedNatStepValue ConLeche.SetModel.natStepSpace
  apply ConLeche.SetModel.lamV_mem
  · intro index hindex
    rw [encodedNatMotive_app carrier hindex, encodedNatMotive_app carrier (natsucc_mem hindex)]
    exact ConLeche.SetModel.lamV_mem
      (fun previous _ => encodedNatStep_mem encode fallback step hencode hindex previous)
      (fun _ _ => IsTy_of_mem_univ hcarrier)
  · intro _ _
    exact ConLeche.SetModel.IsTy_piV

theorem encodedNatStepValue_app {α : Sort v} (carrier : V) (encode : α → V)
    (fallback : α) (step : Nat → α → α) {index previous : V}
    (hindex : index ∈ˢ (omega : V)) (hprevious : previous ∈ˢ carrier) :
    app (app (encodedNatStepValue carrier encode fallback step) index) previous =
      encodedNatStep encode fallback step index previous := by
  unfold encodedNatStepValue
  rw [ConLeche.SetModel.app_lamV hindex, ConLeche.SetModel.app_lamV hprevious]

theorem encodedNatStepValue_app_encode {α : Sort v} {carrier : V} (encode : α → V)
    (hinj : Function.Injective encode) (fallback : α) (step : Nat → α → α)
    (hencode : ∀ a, encode a ∈ˢ carrier) (n : Nat) (a : α) :
    app (app (encodedNatStepValue carrier encode fallback step) (vnat n)) (encode a) =
      encode (step n a) := by
  rw [encodedNatStepValue_app carrier encode fallback step (vnat_mem_omega n) (hencode a),
    encodedNatStep_vnat_encode encode hinj]

theorem natIter_encodedNatStepValue {α : Sort v} {carrier : V} (encode : α → V)
    (hinj : Function.Injective encode) (fallback : α) (step : Nat → α → α)
    (hencode : ∀ a, encode a ∈ˢ carrier) (Z : α) (n : Nat) :
    natIter (encode Z) (encodedNatStepValue carrier encode fallback step) n =
      encode (Nat.rec (motive := fun _ => α) Z step n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change app (app (encodedNatStepValue carrier encode fallback step) (vnat n))
      (natIter (encode Z) (encodedNatStepValue carrier encode fallback step) n) =
        encode (step n (Nat.rec (motive := fun _ => α) Z step n))
    rw [ih, encodedNatStepValue_app_encode encode hinj fallback step hencode]

/-- The full source natRecV tower, with all four real membership premises
constructed from the carrier and encoding hypotheses. -/
theorem encodedNatRecV_app {α : Sort v} {level : Nat} {carrier : V} (encode : α → V)
    (hinj : Function.Injective encode) (step : Nat → α → α) (Z : α) (n : Nat)
    (hcarrier : carrier ∈ˢ (univ level : V)) (hencode : ∀ a, encode a ∈ˢ carrier) :
    app (app (app (app (ConLeche.SetModel.natRecV V level) (encodedNatMotive carrier)) (encode Z))
      (encodedNatStepValue carrier encode Z step)) (vnat n) =
        encode (Nat.rec (motive := fun _ => α) Z step n) := by
  rw [ConLeche.SetModel.natRecV_app V (encodedNatMotive_mem hcarrier)
    (encodedNatSeed_mem encode Z hencode) (encodedNatStepValue_mem encode Z step hcarrier hencode)
    (vnat_mem_omega n), natrec_vnat]
  exact natIter_encodedNatStepValue encode hinj Z step hencode Z n

/-- This specialization has exactly the source parameters used by production
native-Nat recursion conversion: V, its instance, step, seed, and index. -/
theorem nativeNatRec_eq_traceRec (step : Nat → Nat → Nat) (Z n : Nat) :
    (vnat (Nat.rec (motive := fun _ => Nat) Z step n) : V) =
      traceRec (encodedNatStep (vnat (V := V)) Z step) (vnat Z) (vnat n) :=
  encodedNatRec_eq_traceRec (vnat (V := V)) (fun _ _ h => vnat_inj h) step Z n

end Semantic.Source
