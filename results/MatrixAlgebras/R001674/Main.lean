import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 10`
matrix has border rank at least 70. The second flattening has an identity submatrix of size 70. -/

namespace MatrixAlgebras.R001674

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 10`
matrix has border rank at least 70. -/
theorem main (F : Type) [Field F] [CharZero F] :
    70 ≤ borderRank (Tensor.matMul (R := F) 2 7 10) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 7) (p := 10)
    (by norm_num)

end MatrixAlgebras.R001674
