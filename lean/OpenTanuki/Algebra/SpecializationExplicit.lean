import OpenTanuki.Algebra.Specialization
import OpenTanuki.Algebra.HermannBound.Certificate

/-!
# Explicit specialization of polynomial systems at radix points

Let `z = (z_i)_{i ∈ σ}` be parameters and `w = (w_j)_{j ∈ τ}` unknowns, with at most `v`
unknowns. Let `f_ν(z, w)`, `ν ∈ κ`, be finitely many polynomials in the unknowns with
coefficients in `ℤ[z]`, of total degree at most `d` in the unknowns. Write `‖c‖₁` for the sum of
the absolute values of the integer coefficients of `c ∈ ℤ[z]`. Suppose every coefficient `c` of
every `f_ν` has degree at most `δ` in each parameter and satisfies `‖c‖₁ ≤ H`, with `H ≥ 1`. Let
`ι` number the parameters injectively, and for a natural number `J` put `E = δ J + 1` and
`B = 2 (J H)^J + 1`.

The module `OpenTanuki.Algebra.Specialization` states the following with the proposition
`EffectiveCertificateBound` as a hypothesis. If the `f_ν` have no common zero over an
algebraically closed field containing `ℤ[z]`, and `J ≥ ((2d)^{2^v} + d + 1)^v`, then the `f_ν`
specialized at `z_i = B^{E^{ι i}}` have no common zero in any commutative ring of characteristic
zero. The module `OpenTanuki.Algebra.HermannBound.Certificate` proves the proposition as
`OpenTanuki.effectiveCertificateBound`. This module combines the two and states the explicit
forms without the hypothesis.

* `exists_certificate_of_totalDegree_le` gives certificates `∑ ν, g_ν f_ν = 1` with
  `deg g_ν + deg f_ν ≤ (2d)^{2^v} + d`, where `deg` is the total degree in the unknowns.
* `not_exists_common_zero_radix_of_certificateRows_le` is the specialization for every
  `J ≥ ((2d)^{2^v} + d + 1)^v`.
* `not_exists_common_zero_radix_exponentBound` is the case `J = 2^{4^v}`, for `d ≤ 3` and
  `v ≥ 4`.
* `not_exists_common_zero_radix_exponentBound_generic` is that case over the algebraic closure
  of the field `ℚ(z)` of rational functions in the parameters.
-/

universe u

namespace OpenTanuki.Specialization

open MvPolynomial

section Explicit

variable {σ τ κ : Type*} [Fintype τ] [Fintype κ]

/-- Certificates of degree at most `(2d)^{2^v} + d`. Let `φ` embed `ℤ[z]` into an algebraically
closed field `K`, and let `f_ν` be polynomials in at most `v` unknowns, of total degree at most
`d` in the unknowns, without a common zero over `K`. Then `∑ ν, g_ν f_ν = 1` over `K` for some
polynomials `g_ν` with `deg g_ν + deg f_ν ≤ (2d)^{2^v} + d`. -/
theorem exists_certificate_of_totalDegree_le (f : κ → MvPolynomial τ (MvPolynomial σ ℤ))
    {d v : ℕ} (hd : ∀ ν, (f ν).totalDegree ≤ d) (hv : Fintype.card τ ≤ v) {K : Type u} [Field K]
    [IsAlgClosed K] (φ : MvPolynomial σ ℤ →+* K)
    (hno : ¬ ∃ w : τ → K, ∀ ν, eval w (map φ (f ν)) = 0) :
    ∃ g : κ → MvPolynomial τ K, ∑ ν, g ν * map φ (f ν) = 1 ∧
      ∀ ν, (g ν).totalDegree + (f ν).totalDegree ≤ (2 * d) ^ (2 ^ v) + d :=
  exists_certificate_of_effectiveCertificateBound effectiveCertificateBound f hd hv φ hno

/-- The explicit form for any `J ≥ ((2d)^{2^v} + d + 1)^v`. Let `φ` embed `ℤ[z]` into an
algebraically closed field `K`, and let `f_ν` be polynomials in at most `v` unknowns, of total
degree at most `d` in the unknowns, with coefficients of degree at most `δ` in each parameter
and coefficient norm at most `H ≥ 1`. Suppose the `f_ν` have no common zero over `K`. Then for
`E = δ J + 1`, `B = 2 (J H)^J + 1` and an injective numbering `ι` of the parameters, the `f_ν`
specialized at `z_i = B^{E^{ι i}}` have no common zero in any commutative ring of characteristic
zero. -/
theorem not_exists_common_zero_radix_of_certificateRows_le
    (f : κ → MvPolynomial τ (MvPolynomial σ ℤ)) {d v δ H J : ℕ}
    (hd : ∀ ν, (f ν).totalDegree ≤ d) (hδ : ∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ)
    (hH : ∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) (hH1 : 1 ≤ H) (hv : Fintype.card τ ≤ v)
    (hJ : ((2 * d) ^ (2 ^ v) + d + 1) ^ v ≤ J) {K : Type u} [Field K] [IsAlgClosed K]
    (φ : MvPolynomial σ ℤ →+* K) (hφ : Function.Injective φ)
    (hno : ¬ ∃ w : τ → K, ∀ ν, eval w (map φ (f ν)) = 0) (ι : σ → ℕ)
    (hι : Function.Injective ι) (S : Type*) [CommRing S] [CharZero S] :
    ¬ ∃ w : τ → S, ∀ ν,
      aeval w (map (eval (radixPoint (radixExp δ J) (radixBase J H) ι)) (f ν)) = 0 :=
  not_exists_common_zero_of_effectiveCertificateBound effectiveCertificateBound f hd hδ hH hH1
    hv hJ φ hφ hno ι hι S

/-- The explicit form at `J = 2^{4^v}`. Let `φ` embed `ℤ[z]` into an algebraically closed field
`K`, and let `f_ν` be polynomials in at most `v ≥ 4` unknowns, of total degree at most `d ≤ 3`
in the unknowns, with coefficients of degree at most `δ` in each parameter and coefficient norm
at most `H ≥ 1`. Suppose the `f_ν` have no common zero over `K`. Let `J = 2^{4^v}`,
`E = δ J + 1` and `B = 2 (J H)^J + 1`, and let `ι` number the parameters injectively. Then the
`f_ν` specialized at `z_i = B^{E^{ι i}}` have no common zero in any commutative ring of
characteristic zero. -/
theorem not_exists_common_zero_radix_exponentBound
    (f : κ → MvPolynomial τ (MvPolynomial σ ℤ)) {d v δ H : ℕ}
    (hd : ∀ ν, (f ν).totalDegree ≤ d) (hd3 : d ≤ 3)
    (hδ : ∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ)
    (hH : ∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) (hH1 : 1 ≤ H) (hv : Fintype.card τ ≤ v)
    (hv4 : 4 ≤ v) {K : Type u} [Field K] [IsAlgClosed K] (φ : MvPolynomial σ ℤ →+* K)
    (hφ : Function.Injective φ) (hno : ¬ ∃ w : τ → K, ∀ ν, eval w (map φ (f ν)) = 0)
    (ι : σ → ℕ) (hι : Function.Injective ι) (S : Type*) [CommRing S] [CharZero S] :
    ¬ ∃ w : τ → S, ∀ ν, aeval w (map (eval (radixPoint (radixExp δ (exponentBound v))
      (radixBase (exponentBound v) H) ι)) (f ν)) = 0 :=
  not_exists_common_zero_exponentBound effectiveCertificateBound f hd hd3 hδ hH hH1 hv hv4 φ hφ
    hno ι hι S

end Explicit

section Generic

variable {τ κ : Type*} [Fintype τ] [Fintype κ]

/-- The explicit form over the algebraic closure of `ℚ(z)`, at `J = 2^{4^v}`. If the `f_ν` have
no common zero there, the conclusion of `not_exists_common_zero_radix_exponentBound` holds. -/
theorem not_exists_common_zero_radix_exponentBound_generic {σ : Type u}
    (f : κ → MvPolynomial τ (MvPolynomial σ ℤ)) {d v δ H : ℕ}
    (hd : ∀ ν, (f ν).totalDegree ≤ d) (hd3 : d ≤ 3)
    (hδ : ∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ)
    (hH : ∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) (hH1 : 1 ≤ H) (hv : Fintype.card τ ≤ v)
    (hv4 : 4 ≤ v)
    (hno : ¬ ∃ w : τ → RatFuncClosure ℚ σ, ∀ ν, eval w (map (genericEmbedding σ) (f ν)) = 0)
    (ι : σ → ℕ) (hι : Function.Injective ι) (S : Type*) [CommRing S] [CharZero S] :
    ¬ ∃ w : τ → S, ∀ ν, aeval w (map (eval (radixPoint (radixExp δ (exponentBound v))
      (radixBase (exponentBound v) H) ι)) (f ν)) = 0 :=
  not_exists_common_zero_exponentBound_generic effectiveCertificateBound f hd hd3 hδ hH hH1 hv
    hv4 hno ι hι S

end Generic

end OpenTanuki.Specialization
