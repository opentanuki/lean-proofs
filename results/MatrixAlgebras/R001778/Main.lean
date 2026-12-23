import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 7` matrix by a `7 × 9` matrix
has border rank at least 63. The second flattening has an identity submatrix of size 63. -/

namespace MatrixAlgebras.R001778

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 7` matrix by a `7 × 9` matrix
has border rank at least 63. -/
theorem main :
    63 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 7 9) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 7) (p := 9)
    (by norm_num)

end MatrixAlgebras.R001778
