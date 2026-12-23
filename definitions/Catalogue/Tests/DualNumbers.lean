import Catalogue.DualNumbers

/-! Checks of the dual number definitions against the records O000305, M001020, M001021,
M001022, M001023, and M001024. The expected values come
from the multiplication table `ε^2 = 0` and from the records' formulas. -/

namespace Catalogue.Tests.DualNumbers

open Catalogue OpenTanuki MvPolynomial Module

/-- The four products of basis elements, against the multiplication table. -/
theorem basis_mul_basis (R : Type*) [CommRing R] :
    DualNumbers.basis R 0 * DualNumbers.basis R 0 = DualNumbers.basis R 0 ∧
      DualNumbers.basis R 0 * DualNumbers.basis R 1 = DualNumbers.basis R 1 ∧
      DualNumbers.basis R 1 * DualNumbers.basis R 0 = DualNumbers.basis R 1 ∧
      DualNumbers.basis R 1 * DualNumbers.basis R 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 : Polynomial R)
  simp only [Polynomial.eval₂_X_pow] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [DualNumbers.basis, monicQuotientBasis_apply, ← pow_two, h]

/-! Multiplication: `(a + bε)(c + dε) = ac + (ad + bc)ε`. -/

example (R : Type*) [CommRing R] (a b c d : R) :
    dualNumberMultiplication R (a • DualNumbers.basis R 0 + b • DualNumbers.basis R 1) (c • DualNumbers.basis R 0 + d • DualNumbers.basis R 1) =
      (a * c) • DualNumbers.basis R 0 + (a * d + b * c) • DualNumbers.basis R 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis R
  simp only [dualNumberMultiplication, LinearMap.mul_apply', add_mul, mul_add, smul_mul_smul_comm, h00, h01,
    h10, h11]
  module

/-! Squaring: the record's formula `a^2 + 2ab ε`. -/

example (R : Type*) [CommRing R] : dualNumberSquaring R = ![X 0 ^ 2, 2 * X 0 * X 1] := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis R
  funext k
  fin_cases k <;>
    simp [dualNumberSquaring, diagonalPolynomial, bilinearTensor, Fin.sum_univ_two, h00, h01, h10, h11] <;>
    ring

/-! Conjugation fixes `1` and negates the second basis element. -/

example (R : Type*) [CommRing R] (a b : R) :
    dualNumberConjugation R (a • DualNumbers.basis R 0 + b • DualNumbers.basis R 1) =
      a • DualNumbers.basis R 0 - b • DualNumbers.basis R 1 := by
  simp [dualNumberConjugation, Hypercomplex.diagonalMap_basis, sub_eq_add_neg]

/-! The norm `a^2` at a sample point, and `z z̄ = N(z)`. -/

example : eval ![3, 4] (dualNumberNorm ℤ 0) = 9 := by
  simp [dualNumberNorm]

example (R : Type*) [CommRing R] (a b : R) :
    (a • DualNumbers.basis R 0 + b • DualNumbers.basis R 1) *
        dualNumberConjugation R (a • DualNumbers.basis R 0 + b • DualNumbers.basis R 1) =
      eval ![a, b] (dualNumberNorm R 0) • DualNumbers.basis R 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis R
  simp only [dualNumberConjugation, map_add, map_smul, Hypercomplex.diagonalMap_basis, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_mul, mul_add, h00, h01, h10, h11, smul_mul_assoc, mul_smul_comm]
  simp [dualNumberNorm]
  module

/-! The inverse agrees with the coordinates of the inverse of the generic element, computed from
the multiplication table by Cramer's rule, and with the record's final formula. -/

example (F : Type*) [Field F] : inverseRational (DualNumbers.basis F) = dualNumberInverse F := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis F
  have hN : StraightLine.Division.vars 2 F 0 ≠ 0 := by
    intro h
    simp [StraightLine.Division.vars] at h
  have h1 : (1 : DualNumbers F) = DualNumbers.basis F 0 := by
    simp [DualNumbers.basis, monicQuotientBasis_apply]
  have hT : structureTensor (DualNumbers.basis F) = ![![![1, 0], ![0, 1]], ![![0, 1], ![0, 0]]] := by
    funext i j o
    rw [structureTensor_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11,
      map_zero, Basis.repr_self, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply] <;>
      fin_cases o <;> simp
  funext k
  simp only [inverseRational, hT, h1, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Fin.sum_univ_two, Basis.repr_self, Finsupp.single_apply, Matrix.mulVec, dotProduct]
  fin_cases k <;> simp [dualNumberInverse, Ring.inverse_eq_inv'] <;> field_simp

example (F : Type*) [Field F] : dualNumberInverse F =
    ![(StraightLine.Division.vars 2 F 0)⁻¹,
      -((StraightLine.Division.vars 2 F 0)⁻¹ ^ 2 * StraightLine.Division.vars 2 F 1)] := by
  have h0 : StraightLine.Division.vars 2 F 0 ≠ 0 := by
    intro h
    simp [StraightLine.Division.vars] at h
  funext k
  fin_cases k <;> simp [dualNumberInverse] <;> field_simp

end Catalogue.Tests.DualNumbers
