import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary

/-! Over every commutative ring with the strong rank condition and for every corner coefficient `λ`,
the one-layer boundary of `(a+1) × (b+1)` by `(b+1) × (c+1)` matrix multiplication has tensor rank
at most `(a+1)(b+1)(c+1)`: its tensor has a nonzero entry only at the pairs of matrix units
`(E_{ij}, E_{jk})`. -/

namespace MatrixAlgebras.R010095

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition and for every `λ ∈ R`, the
one-layer boundary `S_λ` of `⟨a + 1, b + 1, c + 1⟩` has tensor rank at most
`(a + 1) * (b + 1) * (c + 1)`. -/
theorem main (a b c : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] (lam : R) :
    bilinearRank (matrixMultiplicationOneLayerBoundary R a b c lam) ≤ (a + 1) * (b + 1) * (c + 1) := by
  rw [matrixMultiplicationOneLayerBoundary, bilinearRank_tensorBilin]
  refine (tensorRank_le_card_of_support _
    (fun ijk : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) => (finProdFinEquiv (ijk.1, ijk.2.1),
      finProdFinEquiv (ijk.2.1, ijk.2.2))) fun x y z h => ?_).trans_eq (by simp [mul_assoc])
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j', k⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [Tensor.oneLayerBoundary, Equiv.symm_apply_apply] at h
  by_cases hh : i = i' ∧ j = j' ∧ k = k'
  · obtain ⟨-, rfl, -⟩ := hh
    exact ⟨(i, j, k), rfl⟩
  · exact (h (ite_eq_right hh)).elim

end MatrixAlgebras.R010095
