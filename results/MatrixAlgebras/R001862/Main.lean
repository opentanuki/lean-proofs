import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 12`
matrix has border rank at least 108. The second flattening has an identity submatrix of size 108. -/

namespace MatrixAlgebras.R001862

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 12`
matrix has border rank at least 108. -/
theorem main (F : Type) [Field F] [CharZero F] :
    108 ≤ borderRank (Tensor.matMul (R := F) 2 9 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 9) (p := 12)
    (by norm_num)

end MatrixAlgebras.R001862
