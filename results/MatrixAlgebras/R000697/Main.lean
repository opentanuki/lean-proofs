import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 15`
matrix has border rank at least 165. The second flattening has an identity submatrix of size 165. -/

namespace MatrixAlgebras.R000697

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 15`
matrix has border rank at least 165. -/
theorem main (F : Type) [Field F] [CharZero F] :
    165 ≤ borderRank (Tensor.matMul (R := F) 2 11 15) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 11) (p := 15)
    (by norm_num)

end MatrixAlgebras.R000697
