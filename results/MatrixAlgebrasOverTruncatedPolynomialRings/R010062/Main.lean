import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.TruncatedCoefficients
import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings

/-! Over every field, the multiplication of the `n × n` matrices over the truncated polynomial ring
`R[t]/(t^d)` has tensor rank at least `n^2 d`. The algebra is associative with an identity and has
dimension `n^2 d`, so the values of its product span it. -/

namespace MatrixAlgebrasOverTruncatedPolynomialRings.R010062

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the multiplication of `M_n(F[t]/(t^d))` has tensor rank at least
`n ^ 2 * d`. -/
theorem main (n d : ℕ) (F : Type*) [Field F] :
    n ^ 2 * d ≤ bilinearRank (matrixMultiplicationOverTruncatedPolynomials n d F) := by
  have h := finrank_le_algebraRank F (MatrixAlgebrasOverTruncatedPolynomialRings n d F)
  rw [finrank_eq_of_basis (MatrixAlgebrasOverTruncatedPolynomialRings.basis n d F)] at h
  exact (le_of_eq (by ring)).trans h

end MatrixAlgebrasOverTruncatedPolynomialRings.R010062
