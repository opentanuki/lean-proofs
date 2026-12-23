import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 3` matrix by a `3 × 7` matrix has
border rank at least 21. The second flattening has an identity submatrix of size 21. -/

namespace MatrixAlgebras.R001322

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 3` matrix by a `3 × 7` matrix has
border rank at least 21. -/
theorem main :
    21 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 3 7) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 2) (m := 2) (n := 3) (p := 7)
    (by norm_num)

end MatrixAlgebras.R001322
