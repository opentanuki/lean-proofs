import Catalogue.JordanSpinFactors

/-! Checks of the Jordan spin factor definitions against the records O000232, M000482, M000734,
and M001558: the products of the basis `(1, 0), (0, e_1), (0, e_2)` of `J(F^2)` computed from
`(a, u) ∘ (b, v) = (ab + u · v, av + bu)`, the squaring formula `(a^2 + u · u, 2au)`, and the
quadratic equation `x ∘ x - 2 x_0 x + det(x) e = 0` stated in the determinant's record. -/

namespace Catalogue.Tests.JordanSpinFactors

open Catalogue OpenTanuki MvPolynomial Module

example (F : Type*) [Field F] :
    JordanSpinFactors.basis 2 F 0 * JordanSpinFactors.basis 2 F 0 = JordanSpinFactors.basis 2 F 0 := by
  refine StructAlg.ext fun k => ?_
  rw [JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [Tensor.spinFactor, StructAlg.basis_apply]

example (F : Type*) [Field F] :
    JordanSpinFactors.basis 2 F 0 * JordanSpinFactors.basis 2 F 1 = JordanSpinFactors.basis 2 F 1 := by
  refine StructAlg.ext fun k => ?_
  rw [JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [Tensor.spinFactor, StructAlg.basis_apply]

example (F : Type*) [Field F] :
    JordanSpinFactors.basis 2 F 0 * JordanSpinFactors.basis 2 F 2 = JordanSpinFactors.basis 2 F 2 := by
  refine StructAlg.ext fun k => ?_
  rw [JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [Tensor.spinFactor, StructAlg.basis_apply]

example (F : Type*) [Field F] :
    JordanSpinFactors.basis 2 F 1 * JordanSpinFactors.basis 2 F 0 = JordanSpinFactors.basis 2 F 1 := by
  refine StructAlg.ext fun k => ?_
  rw [JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [Tensor.spinFactor, StructAlg.basis_apply]

example (F : Type*) [Field F] :
    JordanSpinFactors.basis 2 F 1 * JordanSpinFactors.basis 2 F 1 = JordanSpinFactors.basis 2 F 0 := by
  refine StructAlg.ext fun k => ?_
  rw [JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [Tensor.spinFactor, StructAlg.basis_apply]

example (F : Type*) [Field F] :
    JordanSpinFactors.basis 2 F 1 * JordanSpinFactors.basis 2 F 2 = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [Tensor.spinFactor]

example (F : Type*) [Field F] :
    JordanSpinFactors.basis 2 F 2 * JordanSpinFactors.basis 2 F 0 = JordanSpinFactors.basis 2 F 2 := by
  refine StructAlg.ext fun k => ?_
  rw [JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [Tensor.spinFactor, StructAlg.basis_apply]

example (F : Type*) [Field F] :
    JordanSpinFactors.basis 2 F 2 * JordanSpinFactors.basis 2 F 1 = 0 := by
  refine StructAlg.ext fun k => ?_
  rw [JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [Tensor.spinFactor]

example (F : Type*) [Field F] :
    JordanSpinFactors.basis 2 F 2 * JordanSpinFactors.basis 2 F 2 = JordanSpinFactors.basis 2 F 0 := by
  refine StructAlg.ext fun k => ?_
  rw [JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp [Tensor.spinFactor, StructAlg.basis_apply]

/-! Squaring `x = (a, u)` gives `(a^2 + u · u, 2au)`. -/

example (F : Type*) [Field F] : jordanSpinFactorSquaring 2 F =
    ![X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2] := by
  funext k
  fin_cases k <;>
    simp [jordanSpinFactorSquaring, diagonalPolynomial, bilinearTensor, JordanSpinFactors.basis,
      StructAlg.basis_mul_basis_apply, Tensor.spinFactor, Fin.sum_univ_three] <;> ring

/-! Every element satisfies `x ∘ x - 2 x_0 x + det(x) e = 0`, coordinate by coordinate, for
`m = 3`. -/

example (F : Type*) [Field F] (k : Fin 4) :
    jordanSpinFactorSquaring 3 F k - 2 * X 0 * X k +
      (if k = 0 then jordanSpinFactorDeterminant 3 F 0 else 0) = 0 := by
  fin_cases k <;>
    simp [jordanSpinFactorSquaring, jordanSpinFactorDeterminant, diagonalPolynomial,
      bilinearTensor, JordanSpinFactors.basis, StructAlg.basis_mul_basis_apply, Tensor.spinFactor,
      Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- The determinant of `(3, 1, 2)` is `9 - 1 - 4 = 4`. -/
example : eval ![3, 1, 2] (jordanSpinFactorDeterminant 2 ℚ 0) = 4 := by
  simp [jordanSpinFactorDeterminant, Fin.sum_univ_two]
  norm_num

end Catalogue.Tests.JordanSpinFactors
