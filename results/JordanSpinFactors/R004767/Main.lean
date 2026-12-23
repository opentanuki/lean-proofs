import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, a straight-line program for the Jordan product of the spin factor of
dimension 5 uses at least 5 operations, one for each of 5 linearly independent outputs. -/

namespace JordanSpinFactors.R004767

open OpenTanuki

/-- Over the real numbers, every program for the Jordan product of the spin factor of dimension 5
uses at least 5 operations. -/
theorem main :
    5 ≤ StraightLine.totalComplexity (Tensor.spinFactor ℝ 4).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℝ (Tensor.spinFactor ℤ 4) _ (Tensor.spinFactor_eq_cast ℝ 4)
    ![0, 1, 2, 3, 4]
    ![0, 0, 0, 0, 0]
    ![0, 1, 2, 3, 4]
    (by decide +kernel) (by decide +kernel)

end JordanSpinFactors.R004767
