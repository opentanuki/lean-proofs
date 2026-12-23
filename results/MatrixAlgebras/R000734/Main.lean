import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 12` matrix by a `12 × 15`
matrix has border rank at least 180. The second flattening has an identity submatrix of size 180. -/

namespace MatrixAlgebras.R000734

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 12` matrix by a `12 × 15`
matrix has border rank at least 180. -/
theorem main (F : Type) [Field F] [CharZero F] :
    180 ≤ borderRank (Tensor.matMul (R := F) 2 12 15) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 12) (p := 15)
    (by norm_num)

end MatrixAlgebras.R000734
