import OpenTanuki.Catalogue.BilinearCounts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, a straight-line program for the product of a 2 × 2 matrix and
a 2 × 6 matrix uses at least 12 operations, one for each of its linearly independent outputs. -/

namespace MatrixAlgebras.R000941

open OpenTanuki

/-- Over the field with two elements, every program for `⟨2, 2, 6⟩` uses at least 12 operations. -/
theorem main :
    12 ≤ StraightLine.totalComplexity
      (Tensor.matMul 2 2 6 : Tensor _ _ _ (ZMod 2)).bilinearPolynomial :=
  le_trans (by norm_num) (Tensor.le_totalComplexity_matMul (ZMod 2) 2 2 6 (by norm_num))

end MatrixAlgebras.R000941
