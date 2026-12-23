import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 9` matrix by a `9 × 11` matrix
has border rank at least 99. The second flattening has an identity submatrix of size 99. -/

namespace MatrixAlgebras.R001846

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 9` matrix by a `9 × 11` matrix
has border rank at least 99. -/
theorem main :
    99 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 9 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 2) (m := 2) (n := 9) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001846
