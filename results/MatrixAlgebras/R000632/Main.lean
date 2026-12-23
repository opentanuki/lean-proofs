import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 12`
matrix has border rank at least 120. The second flattening has an identity submatrix of size 120. -/

namespace MatrixAlgebras.R000632

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 12`
matrix has border rank at least 120. -/
theorem main (F : Type) [Field F] [CharZero F] :
    120 ≤ borderRank (Tensor.matMul (R := F) 2 10 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 10) (p := 12)
    (by norm_num)

end MatrixAlgebras.R000632
