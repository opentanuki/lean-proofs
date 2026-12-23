import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 15`
matrix has border rank at least 135. The second flattening has an identity submatrix of size 135. -/

namespace MatrixAlgebras.R001883

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 15`
matrix has border rank at least 135. -/
theorem main (F : Type) [Field F] [CharZero F] :
    135 ≤ borderRank (Tensor.matMul (R := F) 2 9 15) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 9) (p := 15)
    (by norm_num)

end MatrixAlgebras.R001883
