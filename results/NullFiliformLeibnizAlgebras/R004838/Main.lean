import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_5 is
computed by a straight-line program with at most 4 operations, by evaluating each output term by
term. -/

namespace NullFiliformLeibnizAlgebras.R004838

open OpenTanuki

/-- Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_5 has total
complexity at most 4. -/
theorem main :
    StraightLine.totalComplexity (Tensor.nullFiliform ℂ 5).bilinearPolynomial ≤ 4 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.nullFiliform ℤ 5) _ (Tensor.nullFiliform_eq_cast ℂ 5)
    (Tensor.nullFiliform_zero_or_one 5)).trans (by decide +kernel)

end NullFiliformLeibnizAlgebras.R004838
