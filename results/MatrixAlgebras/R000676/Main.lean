import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 12`
matrix has border rank at least 132. The second flattening has an identity submatrix of size 132. -/

namespace MatrixAlgebras.R000676

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 12`
matrix has border rank at least 132. -/
theorem main (F : Type) [Field F] [CharZero F] :
    132 ≤ borderRank (Tensor.matMul (R := F) 2 11 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 11) (p := 12)
    (by norm_num)

end MatrixAlgebras.R000676
