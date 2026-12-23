import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 16`
matrix has border rank at least 144. The second flattening has an identity submatrix of size 144. -/

namespace MatrixAlgebras.R001890

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 9` matrix by a `9 × 16`
matrix has border rank at least 144. -/
theorem main (F : Type) [Field F] [CharZero F] :
    144 ≤ borderRank (Tensor.matMul (R := F) 2 9 16) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 9) (p := 16)
    (by norm_num)

end MatrixAlgebras.R001890
