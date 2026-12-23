import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 13`
matrix has border rank at least 143. The second flattening has an identity submatrix of size 143. -/

namespace MatrixAlgebras.R000683

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 11` matrix by a `11 × 13`
matrix has border rank at least 143. -/
theorem main (F : Type) [Field F] [CharZero F] :
    143 ≤ borderRank (Tensor.matMul (R := F) 2 11 13) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 11) (p := 13)
    (by norm_num)

end MatrixAlgebras.R000683
