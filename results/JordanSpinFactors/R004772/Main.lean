import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, the Jordan product of the spin factor of dimension 6 is computed by a
straight-line program with at most 26 operations, by evaluating each output term by term. -/

namespace JordanSpinFactors.R004772

open OpenTanuki

/-- Over the real numbers, the Jordan product of the spin factor of dimension 6 has total complexity
at most 26. -/
theorem main :
    StraightLine.totalComplexity (Tensor.spinFactor ℝ 5).bilinearPolynomial ≤ 26 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.spinFactor ℤ 5) _ (Tensor.spinFactor_eq_cast ℝ 5)
    (Tensor.spinFactor_zero_or_one 5)).trans (by decide +kernel)

end JordanSpinFactors.R004772
