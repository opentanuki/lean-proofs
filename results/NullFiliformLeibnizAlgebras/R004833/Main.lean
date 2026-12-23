import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_4 is
computed by a straight-line program with at most 3 operations, by evaluating each output term by
term. -/

namespace NullFiliformLeibnizAlgebras.R004833

open OpenTanuki

/-- Over the complex numbers, the multiplication of the null-filiform Leibniz algebra NF_4 has total
complexity at most 3. -/
theorem main :
    StraightLine.totalComplexity (Tensor.nullFiliform ℂ 4).bilinearPolynomial ≤ 3 :=
  (Tensor.totalComplexity_le_schoolbook (Tensor.nullFiliform ℤ 4) _ (Tensor.nullFiliform_eq_cast ℂ 4)
    (Tensor.nullFiliform_zero_or_one 4)).trans (by decide +kernel)

end NullFiliformLeibnizAlgebras.R004833
