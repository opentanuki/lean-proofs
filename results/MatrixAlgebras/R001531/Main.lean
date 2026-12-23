import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 8`
matrix has border rank at least 32. The second flattening has an identity submatrix of size 32. -/

namespace MatrixAlgebras.R001531

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 4` matrix by a `4 × 8`
matrix has border rank at least 32. -/
theorem main (F : Type) [Field F] [CharZero F] :
    32 ≤ borderRank (Tensor.matMul (R := F) 2 4 8) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 4) (p := 8)
    (by norm_num)

end MatrixAlgebras.R001531
