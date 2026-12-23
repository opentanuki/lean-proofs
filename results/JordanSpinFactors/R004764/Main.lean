import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, the Jordan product of the spin factor of dimension 4 is computed by a
straight-line program with at most 16 operations, by evaluating each output term by term. -/

namespace JordanSpinFactors.R004764

open OpenTanuki

/-- Over the real numbers, the Jordan product of the spin factor of dimension 4 has total complexity
at most 16. -/
theorem main :
    StraightLine.totalComplexity (Tensor.spinFactor ℝ 3).bilinearPolynomial ≤ 16 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.spinFactor ℤ 3) _ (Tensor.spinFactor_eq_cast ℝ 3)
    (Tensor.spinFactor_zero_or_one 3)).trans (by decide +kernel)

end JordanSpinFactors.R004764
