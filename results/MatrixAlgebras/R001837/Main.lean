import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 11`
matrix has border rank at least 99. The second flattening has an identity submatrix of size 99. -/

namespace MatrixAlgebras.R001837

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 11`
matrix has border rank at least 99. -/
theorem main (F : Type) [Field F] [CharZero F] :
    99 ≤ borderRank (Tensor.matMul (R := F) 2 9 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 9) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001837
