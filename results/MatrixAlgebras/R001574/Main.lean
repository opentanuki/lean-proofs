import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 5` matrix by a `5 × 11` matrix
has border rank at least 55. The second flattening has an identity submatrix of size 55. -/

namespace MatrixAlgebras.R001574

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 5` matrix by a `5 × 11` matrix
has border rank at least 55. -/
theorem main :
    55 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 5 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 2) (m := 2) (n := 5) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001574
