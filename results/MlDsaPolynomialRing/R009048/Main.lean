import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.MlDsaPolynomialRing

/-! Over the field `K` of integers modulo the prime `q = 8380417`, multiplication in the
ML-DSA ring `K[X]/(X^256 + 1)` has tensor rank at least `256`. The ring is unital of dimension
`256`, so the products with the identity give every element, and the values of the product span
the whole ring. -/

namespace MlDsaPolynomialRing.R009048

open OpenTanuki Catalogue Module

/-- Over the field `ZMod 8380417`, multiplication in the ML-DSA ring, of dimension `256`
with the basis `1, X, …, X^255`, has tensor rank at least `256`. -/
theorem main :
    haveI := Module.Finite.of_basis MlDsaPolynomialRing.basis
    256 ≤ bilinearRank mlDsaRingMultiplication := by
  have := Module.Finite.of_basis MlDsaPolynomialRing.basis
  have h := finrank_le_algebraRank (ZMod 8380417) MlDsaPolynomialRing
  rw [finrank_eq_of_basis MlDsaPolynomialRing.basis] at h
  exact h

end MlDsaPolynomialRing.R009048
