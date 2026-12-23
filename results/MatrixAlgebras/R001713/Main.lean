import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 13`
matrix has border rank at least 91. The second flattening has an identity submatrix of size 91. -/

namespace MatrixAlgebras.R001713

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 13`
matrix has border rank at least 91. -/
theorem main (F : Type) [Field F] [CharZero F] :
    91 ≤ borderRank (Tensor.matMul (R := F) 2 7 13) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 7) (p := 13)
    (by norm_num)

end MatrixAlgebras.R001713
