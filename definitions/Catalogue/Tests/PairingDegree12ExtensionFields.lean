import Catalogue.PairingDegree12ExtensionFields

/-! Checks of the degree-12 pairing field definitions against the records O000381, M001374,
M001375, M001376, M001377, M001378, and M001623. For every `p`, `β`, and `ξ`, with `g, h` in the
sextic field `E`, `W := w`, and `ι` the map from `E`: the basis element of index `6j + e` is `w^j`
times the element `e` of the basis of `E`; the product and the square of `g + hw` (the latter
through `fp12Squaring`) follow the records' formulas `(g_0h_0 + vg_1h_1) + (g_0h_1 + g_1h_0)w`
and `(g^2 + vh^2) + 2ghw`; the conjugate of `g + hw` is `g - hw`; the Frobenius map satisfies the
record's examples `σ(u) = β^((p-1)/2) u` for odd `p` and `σ(w) = ξ^((p-1)/6) w` for
`p ≡ 1 (mod 6)`; at every `a = g + hw` whose norm `g^2 - vh^2` is a unit, the rational inverse
takes the value `(g^2 - vh^2)⁻¹(g - hw)` of the record. Cyclotomic squaring is checked at a point
for `p = 7`, `β = 6`, and `ξ = 2 + u`: the element `a = f^((p^6 - 1)(p^2 + 1))` with coordinates
`(2, 4, 0, 1, 2, 4, 4, 6, 4, 2, 1, 6)` lies in the cyclotomic subgroup, and the record's formula
gives `(5, 4, 2, 6, 6, 1, 0, 2, 1, 5, 4, 5)`, which is `a^2`; both were computed outside Lean. A
point outside the subgroup, where the formula and squaring differ, is checked too. -/

namespace Catalogue.Tests.PairingDegree12ExtensionFields

open Catalogue OpenTanuki MvPolynomial Module

section Generic

variable {p : ℕ} {β : ZMod p} {ξ : PairingQuadraticExtensionFields p β}

/-- The map from the sextic field. -/
local notation "ι" => algebraMap (PairingSexticExtensionFields p β ξ)
  (PairingDegree12ExtensionFields p β ξ)

/-- The generator `w`. -/
local notation "W" => (AdjoinRoot.root _ : PairingDegree12ExtensionFields p β ξ)

/-- The generator `v` of the sextic field. -/
local notation "V" => (AdjoinRoot.root _ : PairingSexticExtensionFields p β ξ)

theorem w_sq : W ^ 2 = ι V := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 -
    Polynomial.C (AdjoinRoot.root (Polynomial.X ^ 3 - Polynomial.C ξ) :
      PairingSexticExtensionFields p β ξ))
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  rw [sub_eq_zero.mp h, AdjoinRoot.algebraMap_eq]

/-- The basis element of index `6j + e` is `b_e w^j`, where `b_e` is the element `e` of the basis
`1, u, v, uv, v^2, uv^2` of the sextic field (checked in `Tests.PairingSexticExtensionFields`) and
`w^j` the element `j` of the basis `1, w` over the sextic field. -/
example (e : Fin 6) (j : Fin 2) :
    PairingDegree12ExtensionFields.basis p β ξ (finProdFinEquiv (j, e)) =
      PairingSexticExtensionFields.basis p β ξ e •
        PairingDegree12ExtensionFields.basisOverSextic p β ξ j :=
  PairingDegree12ExtensionFields.basis_apply p β ξ e j

example (j : Fin 2) : PairingDegree12ExtensionFields.basisOverSextic p β ξ j = W ^ (j : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ j

theorem mul_formula (g₀ g₁ h₀ h₁ : PairingSexticExtensionFields p β ξ) :
    (ι g₀ + ι g₁ * W) * (ι h₀ + ι h₁ * W) =
      ι (g₀ * h₀ + V * (g₁ * h₁)) + ι (g₀ * h₁ + g₁ * h₀) * W := by
  simp only [map_add, map_mul]
  linear_combination (ι g₁ * ι h₁) * w_sq

/-- Multiplication: `(g_0 + g_1w)(h_0 + h_1w) = (g_0h_0 + vg_1h_1) + (g_0h_1 + g_1h_0)w`. -/
example (g₀ g₁ h₀ h₁ : PairingSexticExtensionFields p β ξ) :
    fp12Multiplication p β ξ (ι g₀ + ι g₁ * W) (ι h₀ + ι h₁ * W) =
      ι (g₀ * h₀ + V * (g₁ * h₁)) + ι (g₀ * h₁ + g₁ * h₀) * W :=
  (LinearMap.mul_apply' _ _).trans (mul_formula g₀ g₁ h₀ h₁)

/-- Squaring: `(g + hw)^2 = (g^2 + vh^2) + 2ghw`. -/
example (g h : PairingSexticExtensionFields p β ξ) :
    (ι g + ι h * W) * (ι g + ι h * W) = ι (g ^ 2 + V * h ^ 2) + ι (2 * g * h) * W := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  linear_combination (ι h ^ 2) * w_sq

theorem sq_formula (g h : PairingSexticExtensionFields p β ξ) :
    (ι g + ι h * W) * (ι g + ι h * W) = ι (g ^ 2 + V * h ^ 2) + ι (2 * g * h) * W := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  linear_combination (ι h ^ 2) * w_sq

set_option maxHeartbeats 2000000 in
/-- Squaring: at `a = g + hw`, `fp12Squaring` gives the coordinates of
`(g^2 + vh^2) + 2ghw`. -/
example (g h : PairingSexticExtensionFields p β ξ) (o : Fin 12) :
    eval ((PairingDegree12ExtensionFields.basis p β ξ).repr (ι g + ι h * W))
        (fp12Squaring p β ξ o) =
      (PairingDegree12ExtensionFields.basis p β ξ).repr
        (ι (g ^ 2 + V * h ^ 2) + ι (2 * g * h) * W) o := by
  refine (eval_diagonalPolynomial (PairingDegree12ExtensionFields.basis p β ξ)
    (PairingDegree12ExtensionFields.basis p β ξ)
    (LinearMap.mul (ZMod p) (PairingDegree12ExtensionFields p β ξ)) _ o).trans ?_
  rw [LinearMap.mul_apply', sq_formula]

/-- Conjugation: `g + hw ↦ g - hw`. -/
example (g h : PairingSexticExtensionFields p β ξ) :
    fp12Conjugation p β ξ (ι g + ι h * W) = ι g - ι h * W := by
  simp only [fp12Conjugation, AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply, map_add,
    map_mul, AlgHom.commutes, AdjoinRoot.liftAlgHom_root]
  ring

set_option maxHeartbeats 2000000 in
/-- The examples of the record for the Frobenius map: for `p = 6m + 1`, `σ(w) = ξ^((p-1)/6) w`,
from `w^2 = v` and `v^3 = ξ`. -/
example [Fact p.Prime] (m : ℕ) (hp : p = 6 * m + 1) :
    fp12Frobenius p β ξ W =
      ι (algebraMap (PairingQuadraticExtensionFields p β) _ ξ) ^ m * W := by
  have hv : V ^ 3 = algebraMap (PairingQuadraticExtensionFields p β) _ ξ := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 3 - Polynomial.C ξ)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    rw [sub_eq_zero.mp h, AdjoinRoot.algebraMap_eq]
  rw [fp12Frobenius, AlgHom.toLinearMap_apply, FiniteField.frobeniusAlgHom_apply, ZMod.card,
    congrArg (fun n => W ^ n) hp, pow_succ, show 6 * m = 2 * (3 * m) by ring, pow_mul, w_sq,
    ← map_pow, pow_mul, hv, map_pow]

set_option maxHeartbeats 2000000 in
/-- For `p = 2m + 1`, `σ(u) = β^((p-1)/2) u`, from `u^2 = β`. -/
example [Fact p.Prime] (m : ℕ) (hp : p = 2 * m + 1) :
    fp12Frobenius p β ξ (ι (algebraMap (PairingQuadraticExtensionFields p β) _
      (AdjoinRoot.root _))) =
      ι (algebraMap (PairingQuadraticExtensionFields p β) _ (AdjoinRoot.of _ β)) ^ m *
        ι (algebraMap (PairingQuadraticExtensionFields p β) _ (AdjoinRoot.root _)) := by
  have hu : (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C β)) ^ 2 = AdjoinRoot.of _ β := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C β)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    exact sub_eq_zero.mp h
  have hu' : ι (algebraMap (PairingQuadraticExtensionFields p β)
      (PairingSexticExtensionFields p β ξ) (AdjoinRoot.root _)) ^ 2 =
      ι (algebraMap (PairingQuadraticExtensionFields p β) _ (AdjoinRoot.of _ β)) := by
    rw [← map_pow, ← map_pow, hu]
  rw [fp12Frobenius, AlgHom.toLinearMap_apply, FiniteField.frobeniusAlgHom_apply, ZMod.card,
    congrArg (fun n => (ι (algebraMap (PairingQuadraticExtensionFields p β) _
      (AdjoinRoot.root _))) ^ n) hp, pow_succ, pow_mul, hu']

/-- The inverse: at `a = g + hw` with a unit norm `N := g^2 - vh^2`, the rational inverse is
`N⁻¹(g - hw)`. -/
example [Fact p.Prime] (g h : PairingSexticExtensionFields p β ξ)
    (N : (PairingSexticExtensionFields p β ξ)ˣ) (hN : (N : PairingSexticExtensionFields p β ξ) =
      g ^ 2 - V * h ^ 2) :
    let b := PairingDegree12ExtensionFields.basis p β ξ
    let P := mulMatrixPolynomial b
    let num := P.adjugate.mulVec fun o => C (b.repr 1 o)
    let a := ι g + ι h * W
    (∀ k, fp12Inverse p β ξ k = algebraMap _ (StraightLine.Division.RatFun 12 (ZMod p)) (num k) /
        algebraMap _ _ P.det) ∧
      aeval (b.repr a) P.det ≠ 0 ∧
      ∀ k, aeval (b.repr a) (num k) =
        aeval (b.repr a) P.det * b.repr (ι ↑N⁻¹ * (ι g - ι h * W)) k := by
  intro b P num a
  have hinv : a * (ι ↑N⁻¹ * (ι g - ι h * W)) = 1 := by
    have h1 : a * (ι g - ι h * W) = ι ↑N := by
      simp only [a, hN, map_sub, map_mul, map_pow]
      linear_combination (-(ι h) ^ 2) * w_sq
    rw [mul_left_comm, h1, ← map_mul, Units.inv_mul, map_one]
  exact inverseRational_spec b _ _ hinv (by rw [mul_comm]; exact hinv)

end Generic

/-! Cyclotomic squaring at a point of the cyclotomic subgroup, for `p = 7`, `β = 6`, and
`ξ = 2 + u`. -/

/-- The coordinates of `ξ = 2 + u` are `(2, 1)`. -/
theorem repr_xi : ⇑((PairingQuadraticExtensionFields.basis 7 6).repr
    ((PairingQuadraticExtensionFields.basis 7 6).equivFun.symm ![2, 1])) = ![2, 1] := by
  funext i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The product of `F` on coordinates:
`(x_0 + x_1u)(y_0 + y_1u) = (x_0y_0 + 6x_1y_1) + (x_0y_1 + x_1y_0)u`. -/
theorem coordMul_F (x y : Fin 2 → ZMod 7) :
    coordMul (PairingQuadraticExtensionFields.basis 7 6) (ZMod 7) x y =
      ![x 0 * y 0 + 6 * x 1 * y 1, x 0 * y 1 + x 1 * y 0] := by
  funext o
  simp only [coordMul, PairingQuadraticExtensionFields.structureTensor_basis, Fin.sum_univ_two,
    Algebra.algebraMap_self, RingHom.id_apply]
  fin_cases o <;> simp

/-- The point `a`. -/
def cyc : Fin 12 → ZMod 7 := ![2, 4, 0, 1, 2, 4, 4, 6, 4, 2, 1, 6]

example : (fun o => aeval cyc (fp12CyclotomicSquaring 7 6
      ((PairingQuadraticExtensionFields.basis 7 6).equivFun.symm ![2, 1]) o)) =
    ![5, 4, 2, 6, 6, 1, 0, 2, 1, 5, 4, 5] := by
  funext o
  simp only [fp12CyclotomicSquaring, repr_xi]
  fin_cases o <;>
    simp [eval_coordMul, coordMul_F, cyc] <;> decide

/-- Outside the cyclotomic subgroup the record's formula differs from squaring: at
`a = (1, 2, 3, 0, 5, 6, 4, 1, 0, 2, 6, 3)` it gives `(0, 3, 3, 1, 1, 5, 2, 1, 4, 2, 5, 5)`, while
`a^2 = (5, 6, 3, 4, 2, 0, 4, 1, 4, 0, 0, 2)`; both were computed outside Lean. -/
example : (fun o => aeval (![1, 2, 3, 0, 5, 6, 4, 1, 0, 2, 6, 3] : Fin 12 → ZMod 7)
      (fp12CyclotomicSquaring 7 6
        ((PairingQuadraticExtensionFields.basis 7 6).equivFun.symm ![2, 1]) o)) =
    ![0, 3, 3, 1, 1, 5, 2, 1, 4, 2, 5, 5] := by
  funext o
  simp only [fp12CyclotomicSquaring, repr_xi]
  fin_cases o <;> simp [eval_coordMul, coordMul_F] <;> decide

end Catalogue.Tests.PairingDegree12ExtensionFields
