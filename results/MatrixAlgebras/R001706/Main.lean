import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 12`
matrix has border rank at least 84. The second flattening has an identity submatrix of size 84. -/

namespace MatrixAlgebras.R001706

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 12`
matrix has border rank at least 84. -/
theorem main (F : Type) [Field F] [CharZero F] :
    84 ≤ borderRank (Tensor.matMul (R := F) 2 7 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 7) (p := 12)
    (by norm_num)

end MatrixAlgebras.R001706
