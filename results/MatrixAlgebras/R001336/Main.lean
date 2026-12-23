import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 8`
matrix has border rank at least 24. The second flattening has an identity submatrix of size 24. -/

namespace MatrixAlgebras.R001336

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 8`
matrix has border rank at least 24. -/
theorem main (F : Type) [Field F] [CharZero F] :
    24 ≤ borderRank (Tensor.matMul (R := F) 2 3 8) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 8)
    (by norm_num)

end MatrixAlgebras.R001336
