import Catalogue.FiniteBooleanRings
import Catalogue.MatrixRingsOverIntegersModuloPrimePowers

/-! Checks of the definitions of the records O000955 (Finite Boolean rings) and O000956 (Matrix
rings over the integers modulo a prime power). The expected values follow from the records'
constructions: in `𝔽_2^3` the minimal idempotents satisfy `e_1 e_1 = e_1` and `e_1 e_2 = 0`, and
every one of the eight elements is idempotent; in `M_2(ℤ/4)` the matrix units satisfy
`E_12 E_21 = E_11`, and the matrix `2I` is nonzero with square `4I = 0`. -/

namespace Catalogue.Tests.BooleanAndMatrixRings

open Catalogue Module

/-! The Boolean ring `𝔽_2^3`. -/

example : FiniteBooleanRings.basis 3 0 * FiniteBooleanRings.basis 3 0 = FiniteBooleanRings.basis 3 0 ∧
    FiniteBooleanRings.basis 3 0 * FiniteBooleanRings.basis 3 1 = 0 := by
  constructor <;> funext i <;> fin_cases i <;> simp [FiniteBooleanRings.basis]

/-- Every element of `𝔽_2^3` is idempotent, as in every Boolean ring. -/
example : ∀ a : FiniteBooleanRings 3, a * a = a := by
  decide

/-! The matrix ring `M_2(ℤ/4)`, with the matrix units in the order `E_11, E_12, E_21, E_22`. -/

example : MatrixRingsOverIntegersModuloPrimePowers.basis 2 2 2 (finProdFinEquiv (0, 1)) *
    MatrixRingsOverIntegersModuloPrimePowers.basis 2 2 2 (finProdFinEquiv (1, 0)) =
      MatrixRingsOverIntegersModuloPrimePowers.basis 2 2 2 (finProdFinEquiv (0, 0)) := by
  rw [MatrixRingsOverIntegersModuloPrimePowers.basis, MatrixAlgebras.basis_apply,
    MatrixAlgebras.basis_apply, MatrixAlgebras.basis_apply, Matrix.single_mul_single_same, mul_one]

/-- The matrix `2I` is a nonzero nilpotent element of `M_2(ℤ/4)`. -/
example : (2 : MatrixRingsOverIntegersModuloPrimePowers 2 2 2) ≠ 0 ∧
    (2 : MatrixRingsOverIntegersModuloPrimePowers 2 2 2) ^ 2 = 0 := by
  decide

end Catalogue.Tests.BooleanAndMatrixRings
