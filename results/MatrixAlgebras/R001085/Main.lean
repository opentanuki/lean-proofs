import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 3` matrix by a `3 × 11` matrix
has border rank at least 33. The second flattening has an identity submatrix of size 33. -/

namespace MatrixAlgebras.R001085

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 3` matrix by a `3 × 11` matrix
has border rank at least 33. -/
theorem main :
    33 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 3 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 2) (m := 2) (n := 3) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001085
