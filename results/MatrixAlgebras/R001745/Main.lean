import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 7` matrix by a `7 × 8` matrix has
border rank at least 56. The second flattening has an identity submatrix of size 56. -/

namespace MatrixAlgebras.R001745

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 7` matrix by a `7 × 8` matrix has
border rank at least 56. -/
theorem main :
    56 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 7 8) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 2) (m := 2) (n := 7) (p := 8)
    (by norm_num)

end MatrixAlgebras.R001745
