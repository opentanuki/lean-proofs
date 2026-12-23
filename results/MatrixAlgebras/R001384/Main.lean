import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 99`
matrix has border rank at least 297. The second flattening has an identity submatrix of size 297. -/

namespace MatrixAlgebras.R001384

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 99`
matrix has border rank at least 297. -/
theorem main (F : Type) [Field F] [CharZero F] :
    297 ≤ borderRank (Tensor.matMul (R := F) 2 3 99) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 99)
    (by norm_num)

end MatrixAlgebras.R001384
