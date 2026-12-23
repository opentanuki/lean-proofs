import Catalogue.Support.PolynomialCrypto
import Mathlib.Algebra.Field.ZMod

/-! The NTRU convolution rings and their maps: O000384 (NTRU convolution rings), M001386 (NTRU ring
multiplication), and M001387 (NTRU ring inverse).

The ring is `R[x]/(x^n - 1)` over the ring `R := ZMod q` of integers modulo `q`, Mathlib's
`AdjoinRoot (X ^ n - 1)`, with the basis `1, x, …, x^(n - 1)` for `n ≥ 1`. The record of the
inverse asks for a prime `q`, and the inverse is defined for a prime `q`, where `ZMod q` is a field.
The ring and the multiplication accept every `n` and `q`, including `n = 0`, where `x^0 - 1 = 0`
and the ring is `R[x]`, and `q = 0`, where `ZMod 0` is `ℤ`. -/

namespace Catalogue

open OpenTanuki Module

/-- The NTRU convolution ring `R[x]/(x^n - 1)` over the ring `R` of integers modulo `q`. -/
abbrev NtruConvolutionRings (n q : ℕ) : Type :=
  AdjoinRoot (Polynomial.X ^ n - 1 : Polynomial (ZMod q))

/-- The basis `1, x, …, x^(n - 1)` of `R[x]/(x^n - 1)` for `n ≥ 1`, in which `x^i x^j` is
`x^((i + j) mod n)`. -/
noncomputable def NtruConvolutionRings.basis (n q : ℕ) [NeZero n] :
    Basis (Fin n) (ZMod q) (NtruConvolutionRings n q) :=
  monicQuotientBasis _ n (by compute_degree!) (by simp [Polynomial.coeff_one, NeZero.ne n])

/-- NTRU ring multiplication, the bilinear map `(a, b) ↦ ab`, whose coefficients are the cyclic
convolution `c_k := ∑ i < n, a_i b_{(k - i) mod n}`. -/
noncomputable def ntruRingMultiplication (n q : ℕ) :
    NtruConvolutionRings n q →ₗ[ZMod q] NtruConvolutionRings n q →ₗ[ZMod q]
      NtruConvolutionRings n q :=
  LinearMap.mul (ZMod q) (NtruConvolutionRings n q)

/-- The NTRU ring inverse over the field `ZMod q` for a prime `q`, as rational functions of the
coordinates of `a`: the coefficient vector `det(M_a)⁻¹ adj(M_a) e_0` of `a⁻¹`, where `M_a` is the
circulant matrix of multiplication by `a` and `e_0` the coordinate vector of `1`. -/
noncomputable def ntruRingInverse (n q : ℕ) [NeZero n] [Fact q.Prime] :
    Fin n → StraightLine.Division.RatFun n (ZMod q) :=
  inverseRational (NtruConvolutionRings.basis n q)

end Catalogue
