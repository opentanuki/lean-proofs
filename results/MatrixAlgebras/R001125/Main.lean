import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 13`
matrix has border rank at least 39. The second flattening has an identity submatrix of size 39. -/

namespace MatrixAlgebras.R001125

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 13`
matrix has border rank at least 39. -/
theorem main (F : Type) [Field F] [CharZero F] :
    39 ≤ borderRank (Tensor.matMul (R := F) 2 3 13) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 13)
    (by norm_num)

end MatrixAlgebras.R001125
