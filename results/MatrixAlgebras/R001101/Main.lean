import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 12`
matrix has border rank at least 36. The second flattening has an identity submatrix of size 36. -/

namespace MatrixAlgebras.R001101

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 12`
matrix has border rank at least 36. -/
theorem main (F : Type) [Field F] [CharZero F] :
    36 ≤ borderRank (Tensor.matMul (R := F) 2 3 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 12)
    (by norm_num)

end MatrixAlgebras.R001101
