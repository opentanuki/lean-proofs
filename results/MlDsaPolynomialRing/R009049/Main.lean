import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.MlDsaPolynomialRing

/-! Over the field `K` of integers modulo the prime `q = 8380417`, multiplication in the
ML-DSA ring `K[X]/(X^256 + 1)` has tensor rank at most `65536`: expanding both factors in the
basis `1, X, …, X^255` writes the product with one multiplication for each pair of basis elements. -/

namespace MlDsaPolynomialRing.R009049

open OpenTanuki Catalogue Module

/-- Over the field `ZMod 8380417`, multiplication in the ML-DSA ring has tensor rank at
most `256 · 256 = 65536`. -/
theorem main :
    haveI := Module.Finite.of_basis MlDsaPolynomialRing.basis
    bilinearRank mlDsaRingMultiplication ≤ 65536 := by
  have := Module.Finite.of_basis MlDsaPolynomialRing.basis
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod 8380417) (A := MlDsaPolynomialRing)
  rw [finrank_eq_of_basis MlDsaPolynomialRing.basis] at h
  exact h

end MlDsaPolynomialRing.R009049
