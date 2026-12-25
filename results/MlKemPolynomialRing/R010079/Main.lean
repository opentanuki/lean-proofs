import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.MlKemPolynomialRing
/-! The multiplication of the ML-KEM polynomial ring `K[X]/(X^(256) + 1)` over the field `K` with
`3329` elements has tensor rank at most `65536 = 256^2`, the square of the dimension. -/

namespace MlKemPolynomialRing.R010079

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over `ZMod 3329`, the multiplication of the ML-KEM ring has tensor rank at most `65536`. -/
theorem main : bilinearRank mlKemRingMultiplication ≤ 65536 := by
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod 3329) (A := MlKemPolynomialRing)
  rw [finrank_eq_of_basis MlKemPolynomialRing.basis] at h
  exact h

end MlKemPolynomialRing.R010079
