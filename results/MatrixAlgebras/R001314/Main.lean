import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 7`
matrix has border rank at least 21. The second flattening has an identity submatrix of size 21. -/

namespace MatrixAlgebras.R001314

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 7`
matrix has border rank at least 21. -/
theorem main (F : Type) [Field F] [CharZero F] :
    21 ≤ borderRank (Tensor.matMul (R := F) 2 3 7) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 7)
    (by norm_num)

end MatrixAlgebras.R001314
