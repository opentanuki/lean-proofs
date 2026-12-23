import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 7` matrix by a `7 × 11` matrix
has border rank at least 77. The second flattening has an identity submatrix of size 77. -/

namespace MatrixAlgebras.R001690

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 7` matrix by a `7 × 11` matrix
has border rank at least 77. -/
theorem main :
    77 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 7 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 2) (m := 2) (n := 7) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001690
