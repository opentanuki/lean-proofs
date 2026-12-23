import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 15`
matrix has border rank at least 150. The second flattening has an identity submatrix of size 150. -/

namespace MatrixAlgebras.R000653

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 15`
matrix has border rank at least 150. -/
theorem main (F : Type) [Field F] [CharZero F] :
    150 ≤ borderRank (Tensor.matMul (R := F) 2 10 15) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 10) (p := 15)
    (by norm_num)

end MatrixAlgebras.R000653
