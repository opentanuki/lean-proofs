import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_6 is
computed by a straight-line program with at most 5 operations, by evaluating each output term by
term. -/

namespace NullFiliformLeibnizAlgebras.R004843

open OpenTanuki

/-- Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_6 has total
complexity at most 5. -/
theorem main :
    StraightLine.totalComplexity (Tensor.nullFiliform ℂ 6).bilinearPolynomial ≤ 5 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.nullFiliform ℤ 6) _ (Tensor.nullFiliform_eq_cast ℂ 6)
    (Tensor.nullFiliform_zero_or_one 6)).trans (by decide +kernel)

end NullFiliformLeibnizAlgebras.R004843
