import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program for the multiplication of the null-filiform
Leibniz algebra NF_5 uses at least 4 operations, one for each of 4 linearly independent outputs. -/

namespace NullFiliformLeibnizAlgebras.R004837

open OpenTanuki

/-- Over the complex numbers, every program for the multiplication of the null-filiform Leibniz
algebra NF_5 uses at least 4 operations. -/
theorem main :
    4 ≤ StraightLine.totalComplexity (Tensor.nullFiliform ℂ 5).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℂ (Tensor.nullFiliform ℤ 5) _ (Tensor.nullFiliform_eq_cast ℂ 5)
    ![1, 2, 3, 4]
    ![0, 1, 2, 3]
    ![0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel)

end NullFiliformLeibnizAlgebras.R004837
