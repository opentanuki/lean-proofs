import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 15`
matrix has border rank at least 105. The second flattening has an identity submatrix of size 105. -/

namespace MatrixAlgebras.R001720

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 15`
matrix has border rank at least 105. -/
theorem main (F : Type) [Field F] [CharZero F] :
    105 ≤ borderRank (Tensor.matMul (R := F) 2 7 15) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 7) (p := 15)
    (by norm_num)

end MatrixAlgebras.R001720
