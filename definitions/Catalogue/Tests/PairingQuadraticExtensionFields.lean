import Catalogue.PairingQuadraticExtensionFields
import Mathlib.FieldTheory.Finite.Basic

/-! Checks of the quadratic pairing field definitions against the records O000379, M001366,
M001367, M001368, M001369, and M001370, for `p = 7` and `β = 6 = -1`, a non-square modulo `7`.
The values at `a = 3 + 5u` and `b = 2 + 6u` were computed outside Lean from the records' formulas:
`ab = (a_0b_0 + βa_1b_1) + (a_0b_1 + a_1b_0)u = 4`, `a^2 = 5 + 2u`, `N(a) = a_0^2 - βa_1^2 = 6`,
and `a⁻¹ = N(a)⁻¹(a_0 - a_1u) = 4 + 5u`. -/

namespace Catalogue.Tests.PairingQuadraticExtensionFields

open Catalogue OpenTanuki MvPolynomial Module

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

noncomputable abbrev b : Basis (Fin 2) (ZMod 7) (PairingQuadraticExtensionFields 7 6) :=
  PairingQuadraticExtensionFields.basis 7 6

/-- The products of the basis `1, u`: `u^2 = β`. -/
example : structureTensor b = ![![![1, 0], ![0, 1]], ![![0, 1], ![6, 0]]] :=
  PairingQuadraticExtensionFields.structureTensor_basis 7 6

/-- The coordinates of a product. -/
theorem repr_mul (x y : PairingQuadraticExtensionFields 7 6) :
    b.repr (x * y) = ![b.repr x 0 * b.repr y 0 + 6 * b.repr x 1 * b.repr y 1,
      b.repr x 0 * b.repr y 1 + b.repr x 1 * b.repr y 0] := by
  rw [← coordMul_repr]
  funext o
  simp only [coordMul, PairingQuadraticExtensionFields.structureTensor_basis, Fin.sum_univ_two,
    Algebra.algebraMap_self, RingHom.id_apply]
  fin_cases o <;> simp

theorem repr_elem (v : Fin 2 → ZMod 7) : b.repr (b.equivFun.symm v) = v := by
  funext i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- `(3 + 5u)(2 + 6u) = 4`. -/
example : fp2Multiplication 7 6 (b.equivFun.symm ![3, 5]) (b.equivFun.symm ![2, 6]) =
    b.equivFun.symm ![4, 0] := by
  apply b.repr.injective
  ext i
  rw [fp2Multiplication, LinearMap.mul_apply', repr_mul, repr_elem, repr_elem, repr_elem]
  fin_cases i <;> decide

/-- `(3 + 5u)^2 = 5 + 2u`. -/
example : (fun k => eval ![3, 5] (fp2Squaring 7 6 k)) = ![5, 2] := by
  funext k
  have e := eval_diagonalPolynomial b b
    (LinearMap.mul (ZMod 7) (PairingQuadraticExtensionFields 7 6)) (b.equivFun.symm ![3, 5]) k
  rw [repr_elem, LinearMap.mul_apply', repr_mul, repr_elem] at e
  rw [fp2Squaring, e]
  fin_cases k <;> decide

/-- Conjugation: `3 + 5u ↦ 3 - 5u = 3 + 2u`, and it is the Frobenius map `a ↦ a^7`. -/
example : fp2Conjugation 7 6 (b.equivFun.symm ![3, 5]) = b.equivFun.symm ![3, 2] := by
  have hb : ∀ i, b i = AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (6 : ZMod 7)) ^ (i : ℕ) :=
    monicQuotientBasis_apply _ _ _ _
  simp only [fp2Conjugation, AlgHom.toLinearMap_apply, Basis.equivFun_symm_apply,
    Fin.sum_univ_two, map_add, map_smul, hb, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    map_one, AdjoinRoot.liftAlgHom_root]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_neg, ← neg_smul]
  congr 2

theorem u_sq : AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (6 : ZMod 7)) ^ 2 = 6 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (6 : ZMod 7))
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  exact (sub_eq_zero.mp h).trans (map_ofNat _ 6)

theorem seven_eq_zero : (7 : PairingQuadraticExtensionFields 7 6) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 7) (PairingQuadraticExtensionFields 7 6)) 7,
    show (OfNat.ofNat 7 : ZMod 7) = 0 from rfl, map_zero]

/-- The Frobenius map `a ↦ a^7` is the conjugation, since `u^7 = β^3 u = -u`. -/
example : (FiniteField.frobeniusAlgHom (ZMod 7) (PairingQuadraticExtensionFields 7 6)).toLinearMap =
    fp2Conjugation 7 6 := by
  have hb : ∀ i, b i = AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (6 : ZMod 7)) ^ (i : ℕ) :=
    monicQuotientBasis_apply _ _ _ _
  apply b.ext
  intro i
  fin_cases i
  · simp [hb, fp2Conjugation]
  · simp only [Fin.mk_one, hb, Fin.val_one, pow_one, AlgHom.toLinearMap_apply,
      FiniteField.frobeniusAlgHom_apply, ZMod.card, fp2Conjugation, AdjoinRoot.liftAlgHom_root]
    linear_combination (AdjoinRoot.root _ ^ 5 + 6 * AdjoinRoot.root _ ^ 3 +
      36 * AdjoinRoot.root _) * u_sq + (31 * AdjoinRoot.root _) * seven_eq_zero

/-- The norm `N(3 + 5u) = 3^2 - 6·5^2 = 6`. -/
example : aeval ![(3 : ZMod 7), 5] (fp2Norm 7 6 0) = 6 := by
  simp [fp2Norm]
  decide

/-- The inverse `(3 + 5u)⁻¹ = N⁻¹(3 - 5u) = 4 + 5u`: the record's formula at `a = 3 + 5u`,
computed in the field of rational functions and evaluated. -/
example : (3 + 5 * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (6 : ZMod 7))) *
    (4 + 5 * AdjoinRoot.root _) = 1 := by
  linear_combination 25 * u_sq + (23 + 5 * AdjoinRoot.root _) * seven_eq_zero

example :
    let N : MvPolynomial (Fin 2) (ZMod 7) := X 0 ^ 2 - C 6 * X 1 ^ 2
    let num : Fin 2 → MvPolynomial (Fin 2) (ZMod 7) := ![X 0, -X 1]
    (∀ k, fp2Inverse 7 6 k = algebraMap _ (StraightLine.Division.RatFun 2 (ZMod 7))
        (num k) / algebraMap _ _ N) ∧
      aeval ![(3 : ZMod 7), 5] N ≠ 0 ∧
      ∀ k, aeval ![(3 : ZMod 7), 5] (num k) = aeval ![(3 : ZMod 7), 5] N * ![4, 5] k := by
  intro N num
  refine ⟨fun k => ?_, by simp [N]; decide, fun k => ?_⟩
  · have hC : algebraMap (MvPolynomial (Fin 2) (ZMod 7)) (StraightLine.Division.RatFun 2 (ZMod 7))
        (C 6) = algebraMap (ZMod 7) _ 6 := by
      rw [IsScalarTower.algebraMap_apply (ZMod 7) (MvPolynomial (Fin 2) (ZMod 7))
        (StraightLine.Division.RatFun 2 (ZMod 7)), MvPolynomial.algebraMap_eq]
    fin_cases k <;>
      simp [fp2Inverse, StraightLine.Division.vars, num, N, map_sub, map_mul, map_pow, hC, neg_div]
  · fin_cases k <;> simp [num, N] <;> decide

end Catalogue.Tests.PairingQuadraticExtensionFields
