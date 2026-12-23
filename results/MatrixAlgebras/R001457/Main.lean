import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 5`
matrix has border rank at least 20. The second flattening has an identity submatrix of size 20. -/

namespace MatrixAlgebras.R001457

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 5`
matrix has border rank at least 20. -/
theorem main (F : Type) [Field F] [CharZero F] :
    20 ≤ borderRank (Tensor.matMul (R := F) 2 4 5) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 4) (p := 5)
    (by norm_num)

end MatrixAlgebras.R001457
