import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 11`
matrix has border rank at least 44. The second flattening has an identity submatrix of size 44. -/

namespace MatrixAlgebras.R001418

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 11`
matrix has border rank at least 44. -/
theorem main (F : Type) [Field F] [CharZero F] :
    44 ≤ borderRank (Tensor.matMul (R := F) 2 4 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 4) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001418
