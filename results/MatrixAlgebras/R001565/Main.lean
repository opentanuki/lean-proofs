import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 5` matrix by a `5 × 11`
matrix has border rank at least 55. The second flattening has an identity submatrix of size 55. -/

namespace MatrixAlgebras.R001565

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 5` matrix by a `5 × 11`
matrix has border rank at least 55. -/
theorem main (F : Type) [Field F] [CharZero F] :
    55 ≤ borderRank (Tensor.matMul (R := F) 2 5 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 5) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001565
