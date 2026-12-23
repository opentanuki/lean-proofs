import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 25`
matrix has border rank at least 75. The second flattening has an identity submatrix of size 75. -/

namespace MatrixAlgebras.R001217

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 25`
matrix has border rank at least 75. -/
theorem main (F : Type) [Field F] [CharZero F] :
    75 ≤ borderRank (Tensor.matMul (R := F) 2 3 25) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 25)
    (by norm_num)

end MatrixAlgebras.R001217
