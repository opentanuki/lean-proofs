import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 5` matrix by a `5 × 6`
matrix has border rank at least 30. The second flattening has an identity submatrix of size 30. -/

namespace MatrixAlgebras.R001599

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 5` matrix by a `5 × 6`
matrix has border rank at least 30. -/
theorem main (F : Type) [Field F] [CharZero F] :
    30 ≤ borderRank (Tensor.matMul (R := F) 2 5 6) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 5) (p := 6)
    (by norm_num)

end MatrixAlgebras.R001599
