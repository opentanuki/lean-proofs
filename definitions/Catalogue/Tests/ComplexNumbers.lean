import Catalogue.ComplexNumbers

/-! Checks of the complex number definitions against the records O000304, M001015, M001016,
M001017, M001018, and M001019. The expected values come from the multiplication table of the
object's page and from the records' formulas. -/

namespace Catalogue.Tests.ComplexNumbers

open Catalogue OpenTanuki MvPolynomial Module

/-- In `R[i]/(i^2 + 1)` the root `i` satisfies `i^2 = -1`. -/
theorem root_sq (R : Type*) [CommRing R] :
    AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial R) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : Polynomial R)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  linear_combination h

/-! The products of the basis elements `1, i`, against the multiplication table. -/

example (R : Type*) [CommRing R] :
    ComplexNumbers.basis R 0 * ComplexNumbers.basis R 0 = ComplexNumbers.basis R 0 := by
  simp [ComplexNumbers.basis, monicQuotientBasis_apply]

example (R : Type*) [CommRing R] :
    ComplexNumbers.basis R 0 * ComplexNumbers.basis R 1 = ComplexNumbers.basis R 1 := by
  simp [ComplexNumbers.basis, monicQuotientBasis_apply]

example (R : Type*) [CommRing R] :
    ComplexNumbers.basis R 1 * ComplexNumbers.basis R 0 = ComplexNumbers.basis R 1 := by
  simp [ComplexNumbers.basis, monicQuotientBasis_apply]

example (R : Type*) [CommRing R] :
    ComplexNumbers.basis R 1 * ComplexNumbers.basis R 1 = -ComplexNumbers.basis R 0 := by
  simp [ComplexNumbers.basis, monicQuotientBasis_apply, ← pow_two, root_sq]

/-- The four products of basis elements, for use in the checks below. -/
theorem basis_mul_basis (R : Type*) [CommRing R] :
    ComplexNumbers.basis R 0 * ComplexNumbers.basis R 0 = ComplexNumbers.basis R 0 ∧
      ComplexNumbers.basis R 0 * ComplexNumbers.basis R 1 = ComplexNumbers.basis R 1 ∧
      ComplexNumbers.basis R 1 * ComplexNumbers.basis R 0 = ComplexNumbers.basis R 1 ∧
      ComplexNumbers.basis R 1 * ComplexNumbers.basis R 1 = -ComplexNumbers.basis R 0 := by
  simp [ComplexNumbers.basis, monicQuotientBasis_apply, ← pow_two, root_sq]

/-! Squaring: the record's formula `(a^2 - b^2) + 2ab i`. -/

example (R : Type*) [CommRing R] : complexSquaring R = ![X 0 ^ 2 - X 1 ^ 2, 2 * X 0 * X 1] := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis R
  funext k
  fin_cases k <;>
    simp [complexSquaring, diagonalPolynomial, bilinearTensor, Fin.sum_univ_two, h00, h01, h10,
      h11] <;> ring

/-! Conjugation fixes `1` and negates `i`. -/

example (R : Type*) [CommRing R] (a b : R) :
    complexConjugation R (a • ComplexNumbers.basis R 0 + b • ComplexNumbers.basis R 1) =
      a • ComplexNumbers.basis R 0 - b • ComplexNumbers.basis R 1 := by
  simp [complexConjugation, sub_eq_add_neg]

/-! The norm `a^2 + b^2` at `3 + 4i`, and `z z̄ = a^2 + b^2` for `z = a + bi`. -/

example : eval ![3, 4] (complexNorm ℤ 0) = 25 := by
  simp [complexNorm]

example (R : Type*) [CommRing R] (a b : R) :
    (a • ComplexNumbers.basis R 0 + b • ComplexNumbers.basis R 1) *
        complexConjugation R (a • ComplexNumbers.basis R 0 + b • ComplexNumbers.basis R 1) =
      (a ^ 2 + b ^ 2) • ComplexNumbers.basis R 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis R
  simp only [complexConjugation, map_add, map_smul, Basis.constr_basis, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_neg, add_mul, mul_add, smul_mul_smul_comm, h00, h01, h10, h11,
    mul_neg, smul_neg]
  module

/-! The inverse agrees with the coordinates of the inverse of the generic element, computed
from the multiplication table by Cramer's rule. -/

example (F : Type*) [Field F] : inverseRational (ComplexNumbers.basis F) = complexInverse F := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis F
  have hN : StraightLine.Division.vars 2 F 0 ^ 2 + StraightLine.Division.vars 2 F 1 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 2) F) (StraightLine.Division.RatFun 2 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0]) h'
    simp at this
  have h1 : (1 : ComplexNumbers F) = ComplexNumbers.basis F 0 := by
    simp [ComplexNumbers.basis, monicQuotientBasis_apply]
  have hT : structureTensor (ComplexNumbers.basis F) = ![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]] := by
    funext i j o
    rw [structureTensor_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11,
      map_neg, Basis.repr_self, Finsupp.neg_apply, Finsupp.single_apply] <;> fin_cases o <;> simp
  funext k
  simp only [inverseRational, hT, h1, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Fin.sum_univ_two, Basis.repr_self, Finsupp.single_apply, Matrix.mulVec, dotProduct]
  fin_cases k <;> simp [complexInverse, Ring.inverse_eq_inv'] <;> field_simp

end Catalogue.Tests.ComplexNumbers
