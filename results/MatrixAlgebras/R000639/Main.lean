import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 13`
matrix has border rank at least 130. The second flattening has an identity submatrix of size 130. -/

namespace MatrixAlgebras.R000639

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 13`
matrix has border rank at least 130. -/
theorem main (F : Type) [Field F] [CharZero F] :
    130 ≤ borderRank (Tensor.matMul (R := F) 2 10 13) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 10) (p := 13)
    (by norm_num)

end MatrixAlgebras.R000639
