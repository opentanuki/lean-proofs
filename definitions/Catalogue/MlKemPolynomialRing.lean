import Catalogue.Support.PolynomialCrypto

/-! The ML-KEM polynomial ring and its maps: O000382 (ML-KEM polynomial ring), M001379 (ML-KEM ring
multiplication), M001380 (ML-KEM number-theoretic transform), and M001382 (ML-KEM NTT-domain
multiplication).

The ring is `K[X]/(X^256 + 1)` over the field `K := ZMod 3329`, Mathlib's `AdjoinRoot`, with the
basis `1, X, …, X^255`. With `ζ := 17` and `γ_i := ζ^(2 BitRev_7(i) + 1)` for `i < 128`, the
transform takes `f` to the residues `f̂_{2i} + f̂_{2i+1}X` of `f` modulo `X^2 - γ_i`. -/

namespace Catalogue

open OpenTanuki Module

/-- The ML-KEM polynomial ring `K[X]/(X^256 + 1)` over the field `K` of integers modulo
`q := 3329`. -/
abbrev MlKemPolynomialRing : Type :=
  AdjoinRoot (Polynomial.X ^ 256 + 1 : Polynomial (ZMod 3329))

/-- The basis `1, X, …, X^255` of the ML-KEM polynomial ring. -/
noncomputable def MlKemPolynomialRing.basis : Basis (Fin 256) (ZMod 3329) MlKemPolynomialRing :=
  monicQuotientBasis _ 256 (by compute_degree!) (by simp [Polynomial.coeff_one])

/-- `γ_i := ζ^(2 BitRev_7(i) + 1)` with `ζ := 17`, for `i < 128`: the roots of `Y^128 + 1`. -/
def MlKemPolynomialRing.gamma (i : ℕ) : ZMod 3329 :=
  17 ^ (2 * bitRev 7 i + 1)

/-- ML-KEM ring multiplication, the bilinear map `(f, g) ↦ fg`, whose coefficients are
`h_k := ∑ i ≤ k, f_i g_{k-i} - ∑ k < i < 256, f_i g_{256+k-i}`. -/
noncomputable def mlKemRingMultiplication :
    MlKemPolynomialRing →ₗ[ZMod 3329] MlKemPolynomialRing →ₗ[ZMod 3329] MlKemPolynomialRing :=
  LinearMap.mul (ZMod 3329) MlKemPolynomialRing

/-- The ML-KEM number-theoretic transform `f ↦ f̂`, with
`f̂_{2i} := ∑ j < 128, f_{2j} γ_i^j` and `f̂_{2i+1} := ∑ j < 128, f_{2j+1} γ_i^j` for `i < 128`: the
matrix whose entry `(o, m)` is `γ_{⌊o/2⌋}^{⌊m/2⌋}` when `m` and `o` have the same parity and `0`
otherwise, applied to the coefficients of `f`. -/
noncomputable def mlKemNtt : MlKemPolynomialRing →ₗ[ZMod 3329] (Fin 256 → ZMod 3329) :=
  (Matrix.of fun o m : Fin 256 =>
      if (m : ℕ) % 2 = (o : ℕ) % 2 then MlKemPolynomialRing.gamma (o / 2) ^ ((m : ℕ) / 2) else 0
    ).mulVecLin ∘ₗ MlKemPolynomialRing.basis.equivFun.toLinearMap

/-- ML-KEM NTT-domain multiplication of two NTT representations, which multiplies the residues
modulo each `X^2 - γ_i`: `ĥ_{2i} := f̂_{2i} ĝ_{2i} + γ_i f̂_{2i+1} ĝ_{2i+1}` and
`ĥ_{2i+1} := f̂_{2i} ĝ_{2i+1} + f̂_{2i+1} ĝ_{2i}` for `i < 128`. -/
def mlKemNttDomainMultiplication :
    (Fin 256 → ZMod 3329) →ₗ[ZMod 3329] (Fin 256 → ZMod 3329) →ₗ[ZMod 3329]
      (Fin 256 → ZMod 3329) :=
  LinearMap.mk₂ (ZMod 3329)
    (fun f g o => if (o : ℕ) % 2 = 0 then
        f o * g o + MlKemPolynomialRing.gamma (o / 2) * f (o + 1) * g (o + 1)
      else f (o - 1) * g o + f o * g (o - 1))
    (fun f f' g => funext fun o => by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun c f g => funext fun o => by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun f g g' => funext fun o => by simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun c f g => funext fun o => by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

end Catalogue
