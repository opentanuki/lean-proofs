import OpenTanuki.RepresentationTheory.CharacterDegrees
import OpenTanuki.Standard.GroupAlgebra

/-! The rank bounds that the complex character data of a finite group gives for its group algebra.
If `ℂ[G] ≃ₐ M_{d_1}(ℂ) × ⋯ × M_{d_k}(ℂ)`, then the rank of `ℂ[G]` is at least the rank of each
matrix multiplication tensor `⟨d_i, d_i, d_i⟩` and at most the sum of these ranks. -/

namespace OpenTanuki.RepresentationTheory

/-- Let `G` be a finite group with `k` conjugacy classes and character degrees `D`. Then the degrees
can be listed as `d_1, …, d_k`, and the rank of the complex group algebra satisfies
`R(⟨d_i, d_i, d_i⟩) ≤ R(ℂ[G]) ≤ ∑_i R(⟨d_i, d_i, d_i⟩)`. -/
theorem CharacterData.algebraRank_bounds {G : Type*} [Group G] [Fintype G] {k : ℕ}
    {D : Multiset ℕ} (h : CharacterData G k D) :
    ∃ d : Fin k → ℕ, Multiset.map d Finset.univ.val = D ∧
      (∀ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ ℂ) ≤
        algebraRank ℂ (MonoidAlgebra ℂ G)) ∧
      algebraRank ℂ (MonoidAlgebra ℂ G) ≤
        ∑ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ ℂ) := by
  obtain ⟨-, d, -, hD, ⟨e⟩⟩ := h
  exact ⟨d, hD, by simpa only [algebraRank_matrix_eq] using algebraRank_pi_bounds_of_algEquiv e⟩

end OpenTanuki.RepresentationTheory
