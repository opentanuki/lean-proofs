import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 14` matrix
has border rank at least 42. The second flattening has an identity submatrix of size 42. -/

namespace MatrixAlgebras.R001164

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 14` matrix
has border rank at least 42. -/
theorem main :
    42 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 3 14) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 3) (p := 14)
    (by norm_num)

end MatrixAlgebras.R001164
