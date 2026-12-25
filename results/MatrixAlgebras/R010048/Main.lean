import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.MatrixCommutator

/-! Over every commutative ring with the strong rank condition, the commutator of the `n × n`
matrices has tensor rank at most `n^4`, the square of the dimension: expanding both arguments in a
basis uses one product for each pair of basis elements. -/

namespace MatrixAlgebras.R010048

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the commutator of the `n × n`
matrices over `R` has tensor rank at most `n ^ 4`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (matrixCommutator n R) ≤ n ^ 4 := by
  have h := bilinearRank_le_finrank_mul_finrank (matrixCommutator n R)
  rw [finrank_eq_of_basis (MatrixAlgebras.basis n R)] at h
  exact h.trans_eq (by ring)

end MatrixAlgebras.R010048
