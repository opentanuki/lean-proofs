import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 16`
matrix has border rank at least 176. The second flattening has an identity submatrix of size 176. -/

namespace MatrixAlgebras.R000704

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 16`
matrix has border rank at least 176. -/
theorem main (F : Type) [Field F] [CharZero F] :
    176 ≤ borderRank (Tensor.matMul (R := F) 2 11 16) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 11) (p := 16)
    (by norm_num)

end MatrixAlgebras.R000704
