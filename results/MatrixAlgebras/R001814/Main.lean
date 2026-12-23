import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 14`
matrix has border rank at least 112. The second flattening has an identity submatrix of size 112. -/

namespace MatrixAlgebras.R001814

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 14`
matrix has border rank at least 112. -/
theorem main (F : Type) [Field F] [CharZero F] :
    112 ≤ borderRank (Tensor.matMul (R := F) 2 8 14) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 8) (p := 14)
    (by norm_num)

end MatrixAlgebras.R001814
