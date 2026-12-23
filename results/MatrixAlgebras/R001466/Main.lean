import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 4` matrix by a `4 × 5` matrix has
border rank at least 20. The second flattening has an identity submatrix of size 20. -/

namespace MatrixAlgebras.R001466

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 4` matrix by a `4 × 5` matrix has
border rank at least 20. -/
theorem main :
    20 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 4 5) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 2) (m := 2) (n := 4) (p := 5)
    (by norm_num)

end MatrixAlgebras.R001466
