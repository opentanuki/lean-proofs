import Catalogue.MotorAlgebra

/-! Checks of the motor algebra definitions against the records O000346, M001239, M001240,
M001241, M001618, and M001619: the structure constants against the multiplication table of the
object's page, and the maps on sample elements against values computed outside Lean from the
records' formulas, including the inverse formula over `ℚ`, where `x x̃ = 15 + (-10) e_{0123}`. -/

namespace Catalogue.Tests.MotorAlgebra

open Catalogue OpenTanuki MvPolynomial Module

/-- A sample element `x` of the motor algebra over `ℤ`. -/
abbrev x : Fin 8 → ℤ := ![1, 2, -1, 3, 2, -2, 1, 1]

/-- A sample element `y` of the motor algebra over `ℤ`. -/
abbrev y : Fin 8 → ℤ := ![2, -1, 1, 0, 3, 1, 1, -1]

/-! The multiplication table of the page, whose row `j` and column `i` hold the product `ji`. -/

example : structureTensor (MotorAlgebra.basis ℤ) = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  rw [MotorAlgebra.structureTensor_basis]
  decide +kernel

example : StructAlg.equivFun (motorAlgebraProduct ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![3, -2, 6, 9, 8, 0, 0, 14] := by
  decide +kernel

example : ∀ k, eval x (motorAlgebraSquaring ℤ k) = (![-13, 2, -6, 6, -2, -4, 2, 14] : Fin 8 → ℤ) k := by
  have key : ∀ k : Fin 8, (StructAlg.equivFun.symm x * StructAlg.equivFun.symm x :
      MotorAlgebra ℤ) k = (![-13, 2, -6, 6, -2, -4, 2, 14] : Fin 8 → ℤ) k := by
    decide +kernel
  intro k
  exact (eval_diagonalPolynomial (MotorAlgebra.basis ℤ) (MotorAlgebra.basis ℤ) (LinearMap.mul ℤ _)
    (StructAlg.equivFun.symm x) k).trans (key k)

example (z : MotorAlgebra ℤ) (a : Fin 8) :
    motorAlgebraReversion ℤ z a = (![1, -1, -1, -1, -1, -1, -1, 1] : Fin 8 → ℤ) a * z a := by
  rw [motorAlgebraReversion, evenCliffordReversion_apply]
  congr 1
  revert a
  decide +kernel

example : eval x (motorAlgebraSquaredBulkNorm ℤ 0) = 15 := by
  simp only [motorAlgebraSquaredBulkNorm, evenCliffordSquaredNorm, map_sum, map_mul, eval_C,
    map_pow, eval_X]
  decide +kernel

example : StructAlg.equivFun (MotorAlgebra.inverseFormula ℚ (StructAlg.equivFun.symm fun k => (x k : ℚ))) =
    ![(1 / 15 : ℚ), (-4 / 45 : ℚ), (7 / 45 : ℚ), (-1 / 5 : ℚ), (0 : ℚ), (2 / 15 : ℚ), (-1 / 15 : ℚ), (1 / 9 : ℚ)] := by
  have hr := fun z : MotorAlgebra ℚ => StructAlg.ext fun a => evenCliffordReversion_apply z a
  simp only [MotorAlgebra.inverseFormula, motorAlgebraReversion, hr]
  decide +kernel

end Catalogue.Tests.MotorAlgebra
