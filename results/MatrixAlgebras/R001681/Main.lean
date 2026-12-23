import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 11`
matrix has border rank at least 77. The second flattening has an identity submatrix of size 77. -/

namespace MatrixAlgebras.R001681

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 11`
matrix has border rank at least 77. -/
theorem main (F : Type) [Field F] [CharZero F] :
    77 ≤ borderRank (Tensor.matMul (R := F) 2 7 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 7) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001681
