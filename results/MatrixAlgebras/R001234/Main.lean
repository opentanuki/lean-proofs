import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 25` matrix
has border rank at least 75. The second flattening has an identity submatrix of size 75. -/

namespace MatrixAlgebras.R001234

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 25` matrix
has border rank at least 75. -/
theorem main :
    75 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 3 25) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 3) (p := 25)
    (by norm_num)

end MatrixAlgebras.R001234
