import ConLeche.SetModel.TaggedSum
import ConLeche.SetModel.Ops

/-!
# Set-theoretic representation of natural-indexed model fields

Use con-leche's graph and numeral-fibre constructions to represent the actual
supplied function. This does not choose a new universe chain or alter a source
instance. The compiler instantiates and kernel-checks the application law when
it introduces a model-field graph parameter.
-/

namespace Semantic.Source

open ConLeche ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

noncomputable def natFunctionGraph (f : Nat → V) : V :=
  graph (Tower.natFibre f) omega

/-- The actual function value follows the source value-read abstraction. The
graph above is its coding witness, not an unconditional replacement for lamV. -/
noncomputable def natFunctionValue (f : Nat → V) : V :=
  SetModel.lamV omega (Tower.natFibre f)

/-- The source form of the represented natural-function graph contract. -/
def NaturalGraph (G : V) : Prop :=
  (∀ p, p ∈ˢ G → ∃ k a, k ∈ˢ (omega : V) ∧ p = kpair k a) ∧
  (∀ k, k ∈ˢ (omega : V) → ∃ a, kpair k a ∈ˢ G) ∧
  (∀ k a b, kpair k a ∈ˢ G → kpair k b ∈ˢ G → a = b)

theorem natFunctionGraph_graph (f : Nat → V) : NaturalGraph (natFunctionGraph f) := by
  constructor
  · intro p hp
    obtain ⟨k, hk, hpair⟩ := mem_graph.mp hp
    exact ⟨k, Tower.natFibre f k, hk, hpair⟩
  constructor
  · intro k hk
    exact ⟨Tower.natFibre f k, mem_graph.mpr ⟨k, hk, rfl⟩⟩
  · intro k a b ha hb
    obtain ⟨i, _, hi⟩ := mem_graph.mp ha
    obtain ⟨j, _, hj⟩ := mem_graph.mp hb
    obtain ⟨hki, hai⟩ := kpair_inj hi
    obtain ⟨hkj, hbj⟩ := kpair_inj hj
    exact hai.trans ((congrArg (Tower.natFibre f) (hki.symm.trans hkj)).trans hbj.symm)

theorem natFunctionGraph_apply (f : Nat → V) (n : Nat) :
    app (natFunctionGraph f) (vnat n) = f n := by
  rw [natFunctionGraph, app_graph (vnat_mem_omega n), Tower.natFibre_vnat]

theorem natFunctionValue_apply (f : Nat → V) (n : Nat) :
    app (natFunctionValue f) (vnat n) = f n := by
  rw [natFunctionValue, SetModel.app_lamV (vnat_mem_omega n), Tower.natFibre_vnat]

end Semantic.Source
