import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.TruncatedCoefficients
import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings

/-! Over every commutative ring with the strong rank condition, the multiplication of the `n × n`
matrices over the truncated polynomial ring `R[t]/(t^d)` has tensor rank at most `(n^2 d)^2`, the
square of the dimension: expanding both arguments in a basis uses one product for each pair of basis
elements. -/

namespace MatrixAlgebrasOverTruncatedPolynomialRings.R010063

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the multiplication of
`M_n(R[t]/(t^d))` has tensor rank at most `(n ^ 2 * d) ^ 2`. -/
theorem main (n d : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (matrixMultiplicationOverTruncatedPolynomials n d R) ≤ (n ^ 2 * d) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (matrixMultiplicationOverTruncatedPolynomials n d R)
  rw [finrank_eq_of_basis (MatrixAlgebrasOverTruncatedPolynomialRings.basis n d R)] at h
  exact h.trans_eq (by ring)

end MatrixAlgebrasOverTruncatedPolynomialRings.R010063
