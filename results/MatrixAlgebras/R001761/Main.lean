import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 9`
matrix has border rank at least 63. The second flattening has an identity submatrix of size 63. -/

namespace MatrixAlgebras.R001761

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 9`
matrix has border rank at least 63. -/
theorem main (F : Type) [Field F] [CharZero F] :
    63 ≤ borderRank (Tensor.matMul (R := F) 2 7 9) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 7) (p := 9)
    (by norm_num)

end MatrixAlgebras.R001761
