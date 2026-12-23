import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 13`
matrix has border rank at least 104. The second flattening has an identity submatrix of size 104. -/

namespace MatrixAlgebras.R001807

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 8` matrix by a `8 × 13`
matrix has border rank at least 104. -/
theorem main (F : Type) [Field F] [CharZero F] :
    104 ≤ borderRank (Tensor.matMul (R := F) 2 8 13) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 8) (p := 13)
    (by norm_num)

end MatrixAlgebras.R001807
