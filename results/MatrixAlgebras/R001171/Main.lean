import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 15`
matrix has border rank at least 45. The second flattening has an identity submatrix of size 45. -/

namespace MatrixAlgebras.R001171

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 15`
matrix has border rank at least 45. -/
theorem main (F : Type) [Field F] [CharZero F] :
    45 ≤ borderRank (Tensor.matMul (R := F) 2 3 15) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 15)
    (by norm_num)

end MatrixAlgebras.R001171
