import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, the Jordan product of the spin factor of dimension 3 is computed by a
straight-line program with at most 11 operations, by evaluating each output term by term. -/

namespace JordanSpinFactors.R004760

open OpenTanuki

/-- Over the real numbers, the Jordan product of the spin factor of dimension 3 has total complexity
at most 11. -/
theorem main :
    StraightLine.totalComplexity (Tensor.spinFactor ℝ 2).bilinearPolynomial ≤ 11 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.spinFactor ℤ 2) _ (Tensor.spinFactor_eq_cast ℝ 2)
    (Tensor.spinFactor_zero_or_one 2)).trans (by decide +kernel)

end JordanSpinFactors.R004760
