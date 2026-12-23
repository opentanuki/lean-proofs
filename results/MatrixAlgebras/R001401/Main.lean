import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 99` matrix
has border rank at least 297. The second flattening has an identity submatrix of size 297. -/

namespace MatrixAlgebras.R001401

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 3` matrix by a `3 × 99` matrix
has border rank at least 297. -/
theorem main :
    297 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 3 99) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 3) (m := 2) (n := 3) (p := 99)
    (by norm_num)

end MatrixAlgebras.R001401
