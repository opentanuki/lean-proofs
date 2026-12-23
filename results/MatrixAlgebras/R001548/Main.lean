import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 4` matrix by a `4 × 8` matrix
has border rank at least 32. The second flattening has an identity submatrix of size 32. -/

namespace MatrixAlgebras.R001548

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 4` matrix by a `4 × 8` matrix
has border rank at least 32. -/
theorem main :
    32 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 4 8) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 4) (p := 8)
    (by norm_num)

end MatrixAlgebras.R001548
