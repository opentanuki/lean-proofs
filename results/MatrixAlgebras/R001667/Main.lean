import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 6` matrix by a `6 × 9`
matrix has border rank at least 54. The second flattening has an identity submatrix of size 54. -/

namespace MatrixAlgebras.R001667

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 6` matrix by a `6 × 9`
matrix has border rank at least 54. -/
theorem main (F : Type) [Field F] [CharZero F] :
    54 ≤ borderRank (Tensor.matMul (R := F) 2 6 9) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 6) (p := 9)
    (by norm_num)

end MatrixAlgebras.R001667
