import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 8` matrix
has border rank at least 24. The second flattening has an identity submatrix of size 24. -/

namespace MatrixAlgebras.R001351

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 8` matrix
has border rank at least 24. -/
theorem main :
    24 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 3 8) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 3) (p := 8)
    (by norm_num)

end MatrixAlgebras.R001351
