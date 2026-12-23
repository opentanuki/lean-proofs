import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 14`
matrix has border rank at least 140. The second flattening has an identity submatrix of size 140. -/

namespace MatrixAlgebras.R000646

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 14`
matrix has border rank at least 140. -/
theorem main (F : Type) [Field F] [CharZero F] :
    140 ≤ borderRank (Tensor.matMul (R := F) 2 10 14) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 10) (p := 14)
    (by norm_num)

end MatrixAlgebras.R000646
