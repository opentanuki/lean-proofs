import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 12`
matrix has border rank at least 48. The second flattening has an identity submatrix of size 48. -/

namespace MatrixAlgebras.R001427

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 12`
matrix has border rank at least 48. -/
theorem main (F : Type) [Field F] [CharZero F] :
    48 ≤ borderRank (Tensor.matMul (R := F) 2 4 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 4) (p := 12)
    (by norm_num)

end MatrixAlgebras.R001427
