import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 3` matrix by a `3 × 13` matrix
has border rank at least 39. The second flattening has an identity submatrix of size 39. -/

namespace MatrixAlgebras.R001134

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 3` matrix by a `3 × 13` matrix
has border rank at least 39. -/
theorem main :
    39 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 3 13) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 2) (m := 2) (n := 3) (p := 13)
    (by norm_num)

end MatrixAlgebras.R001134
