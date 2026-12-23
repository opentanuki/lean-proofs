import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, the Jordan product of the spin factor of dimension 5 is computed by a
straight-line program with at most 21 operations, by evaluating each output term by term. -/

namespace JordanSpinFactors.R004768

open OpenTanuki

/-- Over the real numbers, the Jordan product of the spin factor of dimension 5 has total complexity
at most 21. -/
theorem main :
    StraightLine.totalComplexity (Tensor.spinFactor ℝ 4).bilinearPolynomial ≤ 21 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.spinFactor ℤ 4) _ (Tensor.spinFactor_eq_cast ℝ 4)
    (Tensor.spinFactor_zero_or_one 4)).trans (by decide +kernel)

end JordanSpinFactors.R004768
