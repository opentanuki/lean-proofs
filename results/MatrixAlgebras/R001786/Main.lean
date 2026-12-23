import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 10`
matrix has border rank at least 80. The second flattening has an identity submatrix of size 80. -/

namespace MatrixAlgebras.R001786

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 10`
matrix has border rank at least 80. -/
theorem main (F : Type) [Field F] [CharZero F] :
    80 ≤ borderRank (Tensor.matMul (R := F) 2 8 10) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 8) (p := 10)
    (by norm_num)

end MatrixAlgebras.R001786
