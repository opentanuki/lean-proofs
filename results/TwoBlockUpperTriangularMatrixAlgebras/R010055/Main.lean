import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.TriangularMatrixAlgebras
/-! Over every commutative ring with the strong rank condition, the multiplication of the two-block
upper triangular matrices `T_{a,b}` has tensor rank at most `(a^2 + ab + b^2)^2`, the square of the
dimension: expanding both arguments in a basis uses one product for each pair of basis elements. -/

namespace TwoBlockUpperTriangularMatrixAlgebras.R010055

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the multiplication of
`T_{a,b}(R)` has tensor rank at most `(a ^ 2 + a * b + b ^ 2) ^ 2`. -/
theorem main (a b : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (twoBlockUpperTriangularMatrixMultiplication a b R) ≤ (a ^ 2 + a * b + b ^ 2) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (twoBlockUpperTriangularMatrixMultiplication a b R)
  rw [finrank_eq_of_basis (TwoBlockUpperTriangularMatrixAlgebras.basis a b R)] at h
  exact h.trans_eq (sq _).symm

end TwoBlockUpperTriangularMatrixAlgebras.R010055
