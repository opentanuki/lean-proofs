import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program for the multiplication of the null-filiform
Leibniz algebra NF_6 uses at least 5 operations, one for each of 5 linearly independent outputs. -/

namespace NullFiliformLeibnizAlgebras.R004842

open OpenTanuki

/-- Over the complex numbers, every program for the multiplication of the null-filiform Leibniz
algebra NF_6 uses at least 5 operations. -/
theorem main :
    5 ≤ StraightLine.totalComplexity (Tensor.nullFiliform ℂ 6).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℂ (Tensor.nullFiliform ℤ 6) _ (Tensor.nullFiliform_eq_cast ℂ 6)
    ![1, 2, 3, 4, 5]
    ![0, 1, 2, 3, 4]
    ![0, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel)

end NullFiliformLeibnizAlgebras.R004842
