import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program for the multiplication of the null-filiform
Leibniz algebra NF_4 uses at least 3 operations, one for each of 3 linearly independent outputs. -/

namespace NullFiliformLeibnizAlgebras.R004832

open OpenTanuki

/-- Over the complex numbers, every program for the multiplication of the null-filiform Leibniz
algebra NF_4 uses at least 3 operations. -/
theorem main :
    3 ≤ StraightLine.totalComplexity (Tensor.nullFiliform ℂ 4).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℂ (Tensor.nullFiliform ℤ 4) _ (Tensor.nullFiliform_eq_cast ℂ 4)
    ![1, 2, 3]
    ![0, 1, 2]
    ![0, 0, 0]
    (by decide +kernel) (by decide +kernel)

end NullFiliformLeibnizAlgebras.R004832
