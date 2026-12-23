import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 9` matrix
has border rank at least 27. The second flattening has an identity submatrix of size 27. -/

namespace MatrixAlgebras.R001376

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 9` matrix
has border rank at least 27. -/
theorem main :
    27 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 3 9) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 3) (p := 9)
    (by norm_num)

end MatrixAlgebras.R001376
