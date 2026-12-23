import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 7`
matrix has border rank at least 28. The second flattening has an identity submatrix of size 28. -/

namespace MatrixAlgebras.R001506

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 7`
matrix has border rank at least 28. -/
theorem main (F : Type) [Field F] [CharZero F] :
    28 ≤ borderRank (Tensor.matMul (R := F) 2 4 7) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 4) (p := 7)
    (by norm_num)

end MatrixAlgebras.R001506
