import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 6` matrix by a `6 × 12` matrix
has border rank at least 72. The second flattening has an identity submatrix of size 72. -/

namespace MatrixAlgebras.R001642

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 6` matrix by a `6 × 12` matrix
has border rank at least 72. -/
theorem main :
    72 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 6 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := ZMod 2) (m := 2) (n := 6) (p := 12)
    (by norm_num)

end MatrixAlgebras.R001642
