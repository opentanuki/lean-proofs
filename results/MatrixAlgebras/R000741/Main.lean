import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 12` matrix by a `12 × 16`
matrix has border rank at least 192. The second flattening has an identity submatrix of size 192. -/

namespace MatrixAlgebras.R000741

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 12` matrix by a `12 × 16`
matrix has border rank at least 192. -/
theorem main (F : Type) [Field F] [CharZero F] :
    192 ≤ borderRank (Tensor.matMul (R := F) 2 12 16) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 12) (p := 16)
    (by norm_num)

end MatrixAlgebras.R000741
