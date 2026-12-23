import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 12` matrix by a `12 × 13`
matrix has border rank at least 156. The second flattening has an identity submatrix of size 156. -/

namespace MatrixAlgebras.R000720

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 12` matrix by a `12 × 13`
matrix has border rank at least 156. -/
theorem main (F : Type) [Field F] [CharZero F] :
    156 ≤ borderRank (Tensor.matMul (R := F) 2 12 13) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 12) (p := 13)
    (by norm_num)

end MatrixAlgebras.R000720
