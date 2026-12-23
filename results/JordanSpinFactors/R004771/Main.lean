import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, a straight-line program for the Jordan product of the spin factor of
dimension 6 uses at least 6 operations, one for each of 6 linearly independent outputs. -/

namespace JordanSpinFactors.R004771

open OpenTanuki

/-- Over the real numbers, every program for the Jordan product of the spin factor of dimension 6
uses at least 6 operations. -/
theorem main :
    6 ≤ StraightLine.totalComplexity (Tensor.spinFactor ℝ 5).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℝ (Tensor.spinFactor ℤ 5) _ (Tensor.spinFactor_eq_cast ℝ 5)
    ![0, 1, 2, 3, 4, 5]
    ![0, 0, 0, 0, 0, 0]
    ![0, 1, 2, 3, 4, 5]
    (by decide +kernel) (by decide +kernel)

end JordanSpinFactors.R004771
