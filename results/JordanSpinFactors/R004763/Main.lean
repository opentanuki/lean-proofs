import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, a straight-line program for the Jordan product of the spin factor of
dimension 4 uses at least 4 operations, one for each of 4 linearly independent outputs. -/

namespace JordanSpinFactors.R004763

open OpenTanuki

/-- Over the real numbers, every program for the Jordan product of the spin factor of dimension 4
uses at least 4 operations. -/
theorem main :
    4 ≤ StraightLine.totalComplexity (Tensor.spinFactor ℝ 3).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℝ (Tensor.spinFactor ℤ 3) _ (Tensor.spinFactor_eq_cast ℝ 3)
    ![0, 1, 2, 3]
    ![0, 0, 0, 0]
    ![0, 1, 2, 3]
    (by decide +kernel) (by decide +kernel)

end JordanSpinFactors.R004763
