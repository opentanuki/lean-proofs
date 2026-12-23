import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 12` matrix
has border rank at least 36. The second flattening has an identity submatrix of size 36. -/

namespace MatrixAlgebras.R001118

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 12` matrix
has border rank at least 36. -/
theorem main :
    36 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 3 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 3) (p := 12)
    (by norm_num)

end MatrixAlgebras.R001118
