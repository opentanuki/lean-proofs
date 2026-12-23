import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 12`
matrix has border rank at least 96. The second flattening has an identity submatrix of size 96. -/

namespace MatrixAlgebras.R001800

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 12`
matrix has border rank at least 96. -/
theorem main (F : Type) [Field F] [CharZero F] :
    96 ≤ borderRank (Tensor.matMul (R := F) 2 8 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 8) (p := 12)
    (by norm_num)

end MatrixAlgebras.R001800
