import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 14`
matrix has border rank at least 42. The second flattening has an identity submatrix of size 42. -/

namespace MatrixAlgebras.R001148

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 14`
matrix has border rank at least 42. -/
theorem main (F : Type) [Field F] [CharZero F] :
    42 ≤ borderRank (Tensor.matMul (R := F) 2 3 14) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 14)
    (by norm_num)

end MatrixAlgebras.R001148
