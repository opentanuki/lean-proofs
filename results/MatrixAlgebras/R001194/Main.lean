import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 16`
matrix has border rank at least 48. The second flattening has an identity submatrix of size 48. -/

namespace MatrixAlgebras.R001194

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 16`
matrix has border rank at least 48. -/
theorem main (F : Type) [Field F] [CharZero F] :
    48 ≤ borderRank (Tensor.matMul (R := F) 2 3 16) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 16)
    (by norm_num)

end MatrixAlgebras.R001194
