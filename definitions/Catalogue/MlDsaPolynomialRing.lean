import Catalogue.Support.PolynomialCrypto

/-! The ML-DSA polynomial ring and its maps: O000383 (ML-DSA polynomial ring), M001383 (ML-DSA ring
multiplication), and M001384 (ML-DSA number-theoretic transform).

The ring is `K[X]/(X^256 + 1)` over the field `K := ZMod 8380417`, Mathlib's `AdjoinRoot`, with the
basis `1, X, …, X^255`. With `ζ := 1753` and `r_i := ζ^(2 BitRev_8(i) + 1)` for `i < 256`, the
roots of `X^256 + 1`, the transform takes `w` to its values `w(r_i)`. -/

namespace Catalogue

open OpenTanuki Module

/-- The ML-DSA polynomial ring `K[X]/(X^256 + 1)` over the field `K` of integers modulo
`q := 8380417 = 2^23 - 2^13 + 1`. -/
abbrev MlDsaPolynomialRing : Type :=
  AdjoinRoot (Polynomial.X ^ 256 + 1 : Polynomial (ZMod 8380417))

/-- The basis `1, X, …, X^255` of the ML-DSA polynomial ring. -/
noncomputable def MlDsaPolynomialRing.basis : Basis (Fin 256) (ZMod 8380417) MlDsaPolynomialRing :=
  monicQuotientBasis _ 256 (by compute_degree!) (by simp [Polynomial.coeff_one])

/-- `r_i := ζ^(2 BitRev_8(i) + 1)` with `ζ := 1753`, for `i < 256`: the roots of `X^256 + 1`. -/
def MlDsaPolynomialRing.root (i : ℕ) : ZMod 8380417 :=
  1753 ^ (2 * bitRev 8 i + 1)

/-- ML-DSA ring multiplication, the bilinear map `(a, b) ↦ ab`, whose coefficients are
`c_k := ∑ i ≤ k, a_i b_{k-i} - ∑ k < i < 256, a_i b_{256+k-i}`. -/
noncomputable def mlDsaRingMultiplication :
    MlDsaPolynomialRing →ₗ[ZMod 8380417] MlDsaPolynomialRing →ₗ[ZMod 8380417]
      MlDsaPolynomialRing :=
  LinearMap.mul (ZMod 8380417) MlDsaPolynomialRing

/-- The ML-DSA number-theoretic transform `w ↦ ŵ`, the values `ŵ_i := w(r_i) = ∑ j < 256, w_j r_i^j`
for `i < 256`: the matrix with entries `r_i^j` applied to the coefficients of `w`. -/
noncomputable def mlDsaNtt : MlDsaPolynomialRing →ₗ[ZMod 8380417] (Fin 256 → ZMod 8380417) :=
  (Matrix.of fun i j : Fin 256 => MlDsaPolynomialRing.root i ^ (j : ℕ)).mulVecLin ∘ₗ
    MlDsaPolynomialRing.basis.equivFun.toLinearMap

end Catalogue
