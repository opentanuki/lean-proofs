import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 16` matrix
has border rank at least 48. The second flattening has an identity submatrix of size 48. -/

namespace MatrixAlgebras.R001209

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 16` matrix
has border rank at least 48. -/
theorem main :
    48 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 3 16) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 3) (p := 16)
    (by norm_num)

end MatrixAlgebras.R001209
