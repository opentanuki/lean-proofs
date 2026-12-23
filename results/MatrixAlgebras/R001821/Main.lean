import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 15`
matrix has border rank at least 120. The second flattening has an identity submatrix of size 120. -/

namespace MatrixAlgebras.R001821

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 15`
matrix has border rank at least 120. -/
theorem main (F : Type) [Field F] [CharZero F] :
    120 ≤ borderRank (Tensor.matMul (R := F) 2 8 15) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 8) (p := 15)
    (by norm_num)

end MatrixAlgebras.R001821
