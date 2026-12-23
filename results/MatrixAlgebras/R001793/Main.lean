import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 11`
matrix has border rank at least 88. The second flattening has an identity submatrix of size 88. -/

namespace MatrixAlgebras.R001793

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 11`
matrix has border rank at least 88. -/
theorem main (F : Type) [Field F] [CharZero F] :
    88 ≤ borderRank (Tensor.matMul (R := F) 2 8 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 8) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001793
