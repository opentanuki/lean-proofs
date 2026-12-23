import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 4` matrix by a `4 × 4` matrix
has border rank at least 16. The second flattening has an identity submatrix of size 16. -/

namespace MatrixAlgebras.R001450

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 4` matrix by a `4 × 4` matrix
has border rank at least 16. -/
theorem main :
    16 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 4 4) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 4) (p := 4)
    (by norm_num)

end MatrixAlgebras.R001450
