import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_3 is
computed by a straight-line program with at most 2 operations, by evaluating each output term by
term. -/

namespace NullFiliformLeibnizAlgebras.R004828

open OpenTanuki

/-- Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_3 has total
complexity at most 2. -/
theorem main :
    StraightLine.totalComplexity (Tensor.nullFiliform ℂ 3).bilinearPolynomial ≤ 2 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.nullFiliform ℤ 3) _ (Tensor.nullFiliform_eq_cast ℂ 3)
    (Tensor.nullFiliform_zero_or_one 3)).trans (by decide +kernel)

end NullFiliformLeibnizAlgebras.R004828
