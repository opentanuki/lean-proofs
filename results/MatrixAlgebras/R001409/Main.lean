import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 10`
matrix has border rank at least 40. The second flattening has an identity submatrix of size 40. -/

namespace MatrixAlgebras.R001409

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 10`
matrix has border rank at least 40. -/
theorem main (F : Type) [Field F] [CharZero F] :
    40 ≤ borderRank (Tensor.matMul (R := F) 2 4 10) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 4) (p := 10)
    (by norm_num)

end MatrixAlgebras.R001409
