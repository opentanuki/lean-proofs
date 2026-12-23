import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 14`
matrix has border rank at least 126. The second flattening has an identity submatrix of size 126. -/

namespace MatrixAlgebras.R001876

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 14`
matrix has border rank at least 126. -/
theorem main (F : Type) [Field F] [CharZero F] :
    126 ≤ borderRank (Tensor.matMul (R := F) 2 9 14) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 9) (p := 14)
    (by norm_num)

end MatrixAlgebras.R001876
