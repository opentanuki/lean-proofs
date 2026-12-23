import Catalogue.SplitComplexNumbers

/-! Checks of the split-complex number definitions against the records O000306, M001025,
M001026, M001027, M001028, and M001029. The expected values come
from the multiplication table `j^2 = 1` and from the records' formulas. -/

namespace Catalogue.Tests.SplitComplexNumbers

open Catalogue OpenTanuki MvPolynomial Module

/-- The four products of basis elements, against the multiplication table. -/
theorem basis_mul_basis (R : Type*) [CommRing R] :
    SplitComplexNumbers.basis R 0 * SplitComplexNumbers.basis R 0 = SplitComplexNumbers.basis R 0 ∧
      SplitComplexNumbers.basis R 0 * SplitComplexNumbers.basis R 1 = SplitComplexNumbers.basis R 1 ∧
      SplitComplexNumbers.basis R 1 * SplitComplexNumbers.basis R 0 = SplitComplexNumbers.basis R 1 ∧
      SplitComplexNumbers.basis R 1 * SplitComplexNumbers.basis R 1 = SplitComplexNumbers.basis R 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - 1 : Polynomial R)
  simp only [Polynomial.eval₂_X_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [SplitComplexNumbers.basis, monicQuotientBasis_apply, ← pow_two, sub_eq_zero.mp h]

/-! Multiplication: `(a + bj)(c + dj) = (ac + bd) + (ad + bc)j`. -/

example (R : Type*) [CommRing R] (a b c d : R) :
    splitComplexMultiplication R (a • SplitComplexNumbers.basis R 0 + b • SplitComplexNumbers.basis R 1) (c • SplitComplexNumbers.basis R 0 + d • SplitComplexNumbers.basis R 1) =
      (a * c + b * d) • SplitComplexNumbers.basis R 0 + (a * d + b * c) • SplitComplexNumbers.basis R 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis R
  simp only [splitComplexMultiplication, LinearMap.mul_apply', add_mul, mul_add, smul_mul_smul_comm, h00, h01,
    h10, h11]
  module

/-! Squaring: the record's formula `(a^2 + b^2) + 2ab j`. -/

example (R : Type*) [CommRing R] : splitComplexSquaring R = ![X 0 ^ 2 + X 1 ^ 2, 2 * X 0 * X 1] := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis R
  funext k
  fin_cases k <;>
    simp [splitComplexSquaring, diagonalPolynomial, bilinearTensor, Fin.sum_univ_two, h00, h01, h10, h11] <;>
    ring

/-! Conjugation fixes `1` and negates the second basis element. -/

example (R : Type*) [CommRing R] (a b : R) :
    splitComplexConjugation R (a • SplitComplexNumbers.basis R 0 + b • SplitComplexNumbers.basis R 1) =
      a • SplitComplexNumbers.basis R 0 - b • SplitComplexNumbers.basis R 1 := by
  simp [splitComplexConjugation, Hypercomplex.diagonalMap_basis, sub_eq_add_neg]

/-! The norm `a^2 - b^2` at a sample point, and `z z̄ = N(z)`. -/

example : eval ![3, 4] (splitComplexNorm ℤ 0) = -7 := by
  simp [splitComplexNorm]

example (R : Type*) [CommRing R] (a b : R) :
    (a • SplitComplexNumbers.basis R 0 + b • SplitComplexNumbers.basis R 1) *
        splitComplexConjugation R (a • SplitComplexNumbers.basis R 0 + b • SplitComplexNumbers.basis R 1) =
      eval ![a, b] (splitComplexNorm R 0) • SplitComplexNumbers.basis R 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis R
  simp only [splitComplexConjugation, map_add, map_smul, Hypercomplex.diagonalMap_basis, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_mul, mul_add, h00, h01, h10, h11, smul_mul_assoc, mul_smul_comm]
  simp [splitComplexNorm]
  module

/-! The inverse agrees with the coordinates of the inverse of the generic element, computed from
the multiplication table by Cramer's rule. -/

example (F : Type*) [Field F] : inverseRational (SplitComplexNumbers.basis F) = splitComplexInverse F := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis F
  have hN : StraightLine.Division.vars 2 F 0 ^ 2 - StraightLine.Division.vars 2 F 1 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 2) F) (StraightLine.Division.RatFun 2 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0]) h'
    simp at this
  have h1 : (1 : SplitComplexNumbers F) = SplitComplexNumbers.basis F 0 := by
    simp [SplitComplexNumbers.basis, monicQuotientBasis_apply]
  have hT : structureTensor (SplitComplexNumbers.basis F) = ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]] := by
    funext i j o
    rw [structureTensor_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11,
      Basis.repr_self, Finsupp.single_apply] <;> fin_cases o <;> simp
  funext k
  simp only [inverseRational, hT, h1, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Fin.sum_univ_two, Basis.repr_self, Finsupp.single_apply, Matrix.mulVec, dotProduct]
  fin_cases k <;> simp [splitComplexInverse, Ring.inverse_eq_inv'] <;> field_simp

end Catalogue.Tests.SplitComplexNumbers
