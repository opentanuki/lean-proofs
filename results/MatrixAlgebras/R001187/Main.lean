import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 15` matrix
has border rank at least 45. The second flattening has an identity submatrix of size 45. -/

namespace MatrixAlgebras.R001187

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 15` matrix
has border rank at least 45. -/
theorem main :
    45 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 3 15) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 3) (p := 15)
    (by norm_num)

end MatrixAlgebras.R001187
