import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 5` matrix by a `5 × 9`
matrix has border rank at least 45. The second flattening has an identity submatrix of size 45. -/

namespace MatrixAlgebras.R001608

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 5` matrix by a `5 × 9`
matrix has border rank at least 45. -/
theorem main (F : Type) [Field F] [CharZero F] :
    45 ≤ borderRank (Tensor.matMul (R := F) 2 5 9) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 5) (p := 9)
    (by norm_num)

end MatrixAlgebras.R001608
