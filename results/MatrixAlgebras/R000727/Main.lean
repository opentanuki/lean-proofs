import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 12` matrix by a `12 × 14`
matrix has border rank at least 168. The second flattening has an identity submatrix of size 168. -/

namespace MatrixAlgebras.R000727

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 12` matrix by a `12 × 14`
matrix has border rank at least 168. -/
theorem main (F : Type) [Field F] [CharZero F] :
    168 ≤ borderRank (Tensor.matMul (R := F) 2 12 14) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 12) (p := 14)
    (by norm_num)

end MatrixAlgebras.R000727
