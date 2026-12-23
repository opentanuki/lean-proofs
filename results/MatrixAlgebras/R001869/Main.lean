import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 13`
matrix has border rank at least 117. The second flattening has an identity submatrix of size 117. -/

namespace MatrixAlgebras.R001869

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 13`
matrix has border rank at least 117. -/
theorem main (F : Type) [Field F] [CharZero F] :
    117 ≤ borderRank (Tensor.matMul (R := F) 2 9 13) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 9) (p := 13)
    (by norm_num)

end MatrixAlgebras.R001869
