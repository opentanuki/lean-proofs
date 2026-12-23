import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 11`
matrix has border rank at least 110. The second flattening has an identity submatrix of size 110. -/

namespace MatrixAlgebras.R000625

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 10` matrix by a `10 × 11`
matrix has border rank at least 110. -/
theorem main (F : Type) [Field F] [CharZero F] :
    110 ≤ borderRank (Tensor.matMul (R := F) 2 10 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 10) (p := 11)
    (by norm_num)

end MatrixAlgebras.R000625
