import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 8`
matrix has border rank at least 56. The second flattening has an identity submatrix of size 56. -/

namespace MatrixAlgebras.R001736

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 7` matrix by a `7 × 8`
matrix has border rank at least 56. -/
theorem main (F : Type) [Field F] [CharZero F] :
    56 ≤ borderRank (Tensor.matMul (R := F) 2 7 8) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 7) (p := 8)
    (by norm_num)

end MatrixAlgebras.R001736
