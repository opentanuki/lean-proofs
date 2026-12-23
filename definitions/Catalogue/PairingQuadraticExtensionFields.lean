import Catalogue.Support.PolynomialCrypto
import Mathlib.Algebra.Field.ZMod

/-! The quadratic extension fields for pairings and their maps: O000379 (Quadratic extension fields
for pairings), M001366 (Fp² multiplication), M001367 (Fp² squaring), M001368 (Fp² inverse),
M001369 (Fp² conjugation), and M001370 (Fp² norm).

The algebra is `K[u]/(u^2 - β)` over the ring `K := ZMod p`, the prime field when `p` is prime,
Mathlib's
`AdjoinRoot (X ^ 2 - C β)`, with the basis `1, u`. The record asks for a prime `p > 3` and a
non-square `β`, which make the algebra the field with `p^2` elements; the definitions do not use
these conditions, except that the inverse is defined over the field `ZMod p` for a prime `p`, and
they agree with the record under its conditions. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The quadratic extension `K[u]/(u^2 - β)` of `K := ZMod p` (the prime field when `p` is prime),
in which
`(a_0 + a_1u)(b_0 + b_1u) = (a_0b_0 + βa_1b_1) + (a_0b_1 + a_1b_0)u`. -/
abbrev PairingQuadraticExtensionFields (p : ℕ) (β : ZMod p) : Type :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C β)

/-- The basis `1, u` of `K[u]/(u^2 - β)`. -/
noncomputable def PairingQuadraticExtensionFields.basis (p : ℕ) (β : ZMod p) :
    Basis (Fin 2) (ZMod p) (PairingQuadraticExtensionFields p β) :=
  monicQuotientBasis _ 2 (by compute_degree!) (by simp)

/-- The structure constants of `K[u]/(u^2 - β)` in the basis `1, u`: `1·1 = 1`, `1·u = u·1 = u`,
and `u·u = β`. -/
theorem PairingQuadraticExtensionFields.structureTensor_basis (p : ℕ) (β : ZMod p) :
    structureTensor (PairingQuadraticExtensionFields.basis p β) =
      ![![![1, 0], ![0, 1]], ![![0, 1], ![β, 0]]] := by
  set b := PairingQuadraticExtensionFields.basis p β
  have hb : ∀ i, b i = AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C β) ^ (i : ℕ) :=
    monicQuotientBasis_apply _ _ _ _
  have e0 : b 0 = 1 := by rw [hb, Fin.val_zero, pow_zero]
  have e1 : b 1 = AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C β) := by
    rw [hb, Fin.val_one, pow_one]
  have p11 : b 1 * b 1 = β • b 0 := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C β)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    rw [e0, e1, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq, ← pow_two]
    exact sub_eq_zero.mp h
  funext i j o
  rw [structureTensor_apply]
  have p00 : b 0 * b 0 = b 0 := by rw [e0, one_mul]
  have p01 : b 0 * b 1 = b 1 := by rw [e0, one_mul]
  have p10 : b 1 * b 0 = b 1 := by rw [e0, mul_one]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, p00, p01, p10, p11, map_smul, Basis.repr_self] <;>
    fin_cases o <;> simp

/-- `Fp²` multiplication, the bilinear map `(a, b) ↦ ab` with
`ab = (a_0b_0 + βa_1b_1) + (a_0b_1 + a_1b_0)u`. -/
noncomputable def fp2Multiplication (p : ℕ) (β : ZMod p) :
    PairingQuadraticExtensionFields p β →ₗ[ZMod p] PairingQuadraticExtensionFields p β →ₗ[ZMod p]
      PairingQuadraticExtensionFields p β :=
  LinearMap.mul (ZMod p) (PairingQuadraticExtensionFields p β)

/-- `Fp²` squaring `a ↦ a^2 = (a_0^2 + βa_1^2) + 2a_0a_1u`: the coordinates of `a^2` in the basis
`1, u` as polynomials in `a_0, a_1`. -/
noncomputable def fp2Squaring (p : ℕ) (β : ZMod p) : Fin 2 → MvPolynomial (Fin 2) (ZMod p) :=
  diagonalPolynomial (PairingQuadraticExtensionFields.basis p β)
    (PairingQuadraticExtensionFields.basis p β)
    (LinearMap.mul (ZMod p) (PairingQuadraticExtensionFields p β))

/-- `Fp²` conjugation `a_0 + a_1u ↦ a_0 - a_1u`, the algebra automorphism of `K[u]/(u^2 - β)` that
sends `u` to `-u`, which is the Frobenius map `a ↦ a^p` when `p` is an odd prime and `β` is not a
square, since then `u^p = β^((p-1)/2) u = -u`. -/
noncomputable def fp2Conjugation (p : ℕ) (β : ZMod p) :
    PairingQuadraticExtensionFields p β →ₗ[ZMod p] PairingQuadraticExtensionFields p β :=
  (AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C β) (Algebra.ofId _ _)
    (-AdjoinRoot.root _)
    (by
      have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C β)
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
      simpa using h)).toLinearMap

/-- The `Fp²` norm `N(a) := a ā = a_0^2 - βa_1^2`, as a polynomial in `a_0, a_1`. -/
noncomputable def fp2Norm (p : ℕ) (β : ZMod p) : Fin 1 → MvPolynomial (Fin 2) (ZMod p) :=
  fun _ => X 0 ^ 2 - C β * X 1 ^ 2

/-- The `Fp²` inverse `a⁻¹ := N(a)⁻¹ (a_0 - a_1u)` with `N(a) := a_0^2 - βa_1^2`, as rational
functions of `a_0, a_1` over the field `ZMod p` for a prime `p`. -/
noncomputable def fp2Inverse (p : ℕ) [Fact p.Prime] (β : ZMod p) :
    Fin 2 → StraightLine.Division.RatFun 2 (ZMod p) :=
  let x := StraightLine.Division.vars 2 (ZMod p)
  let N := x 0 ^ 2 - algebraMap (ZMod p) _ β * x 1 ^ 2
  ![x 0 / N, -x 1 / N]

end Catalogue
