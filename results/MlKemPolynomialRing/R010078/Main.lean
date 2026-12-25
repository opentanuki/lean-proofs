import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.MlKemPolynomialRing
/-! The multiplication of the ML-KEM polynomial ring `K[X]/(X^(256) + 1)` over the field `K` with
`3329` elements has tensor rank at least `256`. The ring is a commutative `K`-algebra with an
identity and has the basis `1, X, \ldots, X^(255)`, so the values of its product span it. -/

namespace MlKemPolynomialRing.R010078

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over `ZMod 3329`, the multiplication of the ML-KEM ring `K[X]/(X^256 + 1)` has tensor rank at
least `256`. -/
theorem main : 256 ≤ bilinearRank mlKemRingMultiplication := by
  have h := finrank_le_algebraRank (ZMod 3329) MlKemPolynomialRing
  rw [finrank_eq_of_basis MlKemPolynomialRing.basis] at h
  exact h

end MlKemPolynomialRing.R010078
