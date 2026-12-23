import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 6` matrix by a `6 × 12`
matrix has border rank at least 72. The second flattening has an identity submatrix of size 72. -/

namespace MatrixAlgebras.R001633

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 6` matrix by a `6 × 12`
matrix has border rank at least 72. -/
theorem main (F : Type) [Field F] [CharZero F] :
    72 ≤ borderRank (Tensor.matMul (R := F) 2 6 12) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 6) (p := 12)
    (by norm_num)

end MatrixAlgebras.R001633
