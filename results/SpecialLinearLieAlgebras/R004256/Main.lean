import OpenTanuki.Catalogue.IntTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program for the Lie bracket of sl_3 uses at least 8
operations, one for each of its 8 linearly independent outputs. -/

namespace SpecialLinearLieAlgebras.R004256

open OpenTanuki

/-- Over the complex numbers, every program for the bracket of `sl_3` uses at least 8 operations. -/
theorem main :
    8 ≤ StraightLine.totalComplexity (Tensor.slBracket ℂ 3).bilinearPolynomial :=
  Tensor.le_totalComplexity_of_intWitnesses ℂ (Tensor.slBracket ℤ 3) _
    (Tensor.slBracket_eq_cast ℂ 3)
    ![0, 1, 2, 3, 4, 5, 6, 7]
    ![0, 0, 2, 1, 2, 0, 0, 3]
    ![7, 3, 7, 2, 5, 4, 2, 5]
    (by decide +kernel) (by decide +kernel)

end SpecialLinearLieAlgebras.R004256
