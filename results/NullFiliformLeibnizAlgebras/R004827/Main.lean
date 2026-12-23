import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program for the multiplication of the null-filiform
Leibniz algebra NF_3 uses at least 2 operations, one for each of 2 linearly independent outputs. -/

namespace NullFiliformLeibnizAlgebras.R004827

open OpenTanuki

/-- Over the complex numbers, every program for the multiplication of the null-filiform Leibniz
algebra NF_3 uses at least 2 operations. -/
theorem main :
    2 ≤ StraightLine.totalComplexity (Tensor.nullFiliform ℂ 3).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℂ (Tensor.nullFiliform ℤ 3) _ (Tensor.nullFiliform_eq_cast ℂ 3)
    ![1, 2]
    ![0, 1]
    ![0, 0]
    (by decide +kernel) (by decide +kernel)

end NullFiliformLeibnizAlgebras.R004827
