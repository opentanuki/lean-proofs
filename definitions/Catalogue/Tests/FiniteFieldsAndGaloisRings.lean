import Catalogue.FiniteFields
import Catalogue.GaloisRings

/-! Checks of the definitions of the records O000952 (Finite fields), O000953 (Galois rings), and
M003107 (Galois ring Frobenius map). The expected values were computed outside Lean from the
records' formulas: in `𝔽_9 = 𝔽_3[y]/(y^2 + 1)` the product `y · y = -1 = 2`, and in
`GR(4, 2) = (ℤ/4)[x]/(x^2 + x + 1)`, where `x^3 = 1`, the product `x · x = 3 + 3x`, the Frobenius
image `σ(x) = x^2 = 3 + 3x`, and `σ(σ(x)) = x^4 = x`, since the Frobenius automorphism of
`GR(4, 2)` has order two. -/

namespace Catalogue.Tests.FiniteFieldsAndGaloisRings

open Catalogue Module Polynomial

/-! The field `𝔽_9` with `g := y^2 + 1` over `𝔽_3`. -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The polynomial `g := y^2 + 1`, irreducible over `𝔽_3`. -/
noncomputable abbrev g : Polynomial (ZMod 3) := X ^ 2 + 1

theorem g_degree : g.degree ≤ 2 := by
  unfold g
  compute_degree!

theorem g_coeff : g.coeff 2 = 1 := by
  simp [g, coeff_X_pow, coeff_one]

/-- The class `y` of the variable. -/
noncomputable abbrev y : FiniteFields 3 g := AdjoinRoot.root g

theorem three_eq_zero : (3 : FiniteFields 3 g) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) (FiniteFields 3 g)) 3,
    show (OfNat.ofNat 3 : ZMod 3) = 0 from rfl, map_zero]

theorem y_sq : y ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root g
  simp only [g, eval₂_add, eval₂_X_pow, eval₂_one] at h
  linear_combination h

theorem field_basis_apply (i : Fin 2) : FiniteFields.basis 3 2 g g_degree g_coeff i = y ^ (i : ℕ) :=
  monicQuotientBasis_apply g 2 g_degree g_coeff i

/-- In `𝔽_9` the basis element `y` squares to `-1 = 2`. -/
example :
    FiniteFields.basis 3 2 g g_degree g_coeff 1 * FiniteFields.basis 3 2 g g_degree g_coeff 1 =
      2 * FiniteFields.basis 3 2 g g_degree g_coeff 0 := by
  simp only [field_basis_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  linear_combination y_sq - three_eq_zero

/-! The Galois ring `GR(4, 2)` with `f := x^2 + x + 1` over `ℤ/4`, a divisor of `x^3 - 1`. -/

/-- The polynomial `f := x^2 + x + 1` over `ℤ/4`, whose reduction modulo `2` is irreducible. -/
noncomputable abbrev f : Polynomial (ZMod (2 ^ 2)) := X ^ 2 + X + 1

theorem f_degree : f.degree ≤ 2 := by
  unfold f
  compute_degree!

theorem f_coeff : f.coeff 2 = 1 := by
  simp [f, coeff_X_pow, coeff_X, coeff_one]

/-- The class `x` of the variable. -/
noncomputable abbrev x : GaloisRings 2 2 f := AdjoinRoot.root f

theorem four_eq_zero : (4 : GaloisRings 2 2 f) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod (2 ^ 2)) (GaloisRings 2 2 f)) 4,
    show (OfNat.ofNat 4 : ZMod (2 ^ 2)) = 0 from rfl, map_zero]

theorem x_sq : x ^ 2 = -x - 1 := by
  have h := AdjoinRoot.eval₂_root f
  simp only [f, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at h
  linear_combination h

theorem ring_basis_apply (i : Fin 2) : GaloisRings.basis 2 2 2 f f_degree f_coeff i = x ^ (i : ℕ) :=
  monicQuotientBasis_apply f 2 f_degree f_coeff i

/-- In `GR(4, 2)` the basis element `x` squares to `3 + 3x`. -/
example :
    GaloisRings.basis 2 2 2 f f_degree f_coeff 1 * GaloisRings.basis 2 2 2 f f_degree f_coeff 1 =
      3 * GaloisRings.basis 2 2 2 f f_degree f_coeff 0 +
        3 * GaloisRings.basis 2 2 2 f f_degree f_coeff 1 := by
  simp only [ring_basis_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  linear_combination x_sq - (x + 1) * four_eq_zero

/-- The Frobenius map sends `x` to `x^2 = 3 + 3x`. -/
theorem frobenius_x :
    galoisRingFrobenius 2 2 2 f f_degree f_coeff (GaloisRings.basis 2 2 2 f f_degree f_coeff 1) =
      3 * GaloisRings.basis 2 2 2 f f_degree f_coeff 0 +
        3 * GaloisRings.basis 2 2 2 f f_degree f_coeff 1 := by
  rw [galoisRingFrobenius, Basis.constr_basis]
  simp only [ring_basis_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  linear_combination x_sq - (x + 1) * four_eq_zero

/-- The Frobenius map has order two on `GR(4, 2)`: `σ(σ(x)) = x`. -/
example :
    galoisRingFrobenius 2 2 2 f f_degree f_coeff
        (galoisRingFrobenius 2 2 2 f f_degree f_coeff (GaloisRings.basis 2 2 2 f f_degree f_coeff 1)) =
      GaloisRings.basis 2 2 2 f f_degree f_coeff 1 := by
  rw [frobenius_x]
  have e3 : (3 : GaloisRings 2 2 f) = (3 : ZMod (2 ^ 2)) • (1 : GaloisRings 2 2 f) := by
    rw [Algebra.smul_def, mul_one, map_ofNat]
  rw [e3, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, map_add, map_smul, map_smul,
    galoisRingFrobenius, Basis.constr_basis, Basis.constr_basis]
  simp only [ring_basis_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_zero, mul_one,
    Algebra.smul_def, map_ofNat]
  linear_combination 3 * x_sq - x * four_eq_zero

end Catalogue.Tests.FiniteFieldsAndGaloisRings
