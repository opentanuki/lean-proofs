import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 14`
matrix has border rank at least 154. The second flattening has an identity submatrix of size 154. -/

namespace MatrixAlgebras.R000690

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 14`
matrix has border rank at least 154. -/
theorem main (F : Type) [Field F] [CharZero F] :
    154 ≤ borderRank (Tensor.matMul (R := F) 2 11 14) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 11) (p := 14)
    (by norm_num)

end MatrixAlgebras.R000690
