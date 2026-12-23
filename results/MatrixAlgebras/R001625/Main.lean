import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 5` matrix by a `5 × 9` matrix
has border rank at least 45. The second flattening has an identity submatrix of size 45. -/

namespace MatrixAlgebras.R001625

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 5` matrix by a `5 × 9` matrix
has border rank at least 45. -/
theorem main :
    45 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 5 9) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 5) (p := 9)
    (by norm_num)

end MatrixAlgebras.R001625
