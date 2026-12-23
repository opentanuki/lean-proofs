import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 9`
matrix has border rank at least 36. The second flattening has an identity submatrix of size 36. -/

namespace MatrixAlgebras.R001556

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 9`
matrix has border rank at least 36. -/
theorem main (F : Type) [Field F] [CharZero F] :
    36 ≤ borderRank (Tensor.matMul (R := F) 2 4 9) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 4) (p := 9)
    (by norm_num)

end MatrixAlgebras.R001556
