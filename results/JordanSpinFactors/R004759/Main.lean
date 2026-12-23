import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, a straight-line program for the Jordan product of the spin factor of
dimension 3 uses at least 3 operations, one for each of 3 linearly independent outputs. -/

namespace JordanSpinFactors.R004759

open OpenTanuki

/-- Over the real numbers, every program for the Jordan product of the spin factor of dimension 3
uses at least 3 operations. -/
theorem main :
    3 ≤ StraightLine.totalComplexity (Tensor.spinFactor ℝ 2).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℝ (Tensor.spinFactor ℤ 2) _ (Tensor.spinFactor_eq_cast ℝ 2)
    ![0, 1, 2]
    ![0, 0, 0]
    ![0, 1, 2]
    (by decide +kernel) (by decide +kernel)

end JordanSpinFactors.R004759
