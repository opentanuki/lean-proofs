import OpenTanuki.Algebra.NaiveBounds
import Catalogue.NortonAlgebrasGrassmannGraphs

/-! Over every field of characteristic zero, the Norton product of the Grassmann graph `J_q(n, k)`
has tensor rank at most the square of the dimension `(q ^ n - 1) / (q - 1) - 1` of the algebra:
expanding both factors in the basis writes the map with one product for each pair of basis elements. -/

namespace NortonAlgebrasGrassmannGraphs.R007044

open OpenTanuki Catalogue Module

/-- Over every field of characteristic zero, the Norton product of the Grassmann graph `J_q(n, k)`
has tensor rank at most `((q ^ n - 1) / (q - 1) - 1) ^ 2`: one product for each pair of basis
elements. -/
theorem main (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K) (F : Type*) [Field F] [CharZero F] :
    bilinearRank (nortonGrassmannProduct n k q K σ F) ≤ ((q ^ n - 1) / (q - 1) - 1) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (nortonGrassmannProduct n k q K σ F)
  rw [finrank_eq_of_basis (NortonAlgebrasGrassmannGraphs.basis n k q K σ F)] at h
  exact le_of_le_of_eq h (sq _).symm

end NortonAlgebrasGrassmannGraphs.R007044
