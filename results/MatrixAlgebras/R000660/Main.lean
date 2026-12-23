import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 16`
matrix has border rank at least 160. The second flattening has an identity submatrix of size 160. -/

namespace MatrixAlgebras.R000660

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 16`
matrix has border rank at least 160. -/
theorem main (F : Type) [Field F] [CharZero F] :
    160 ≤ borderRank (Tensor.matMul (R := F) 2 10 16) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 10) (p := 16)
    (by norm_num)

end MatrixAlgebras.R000660
