import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 11`
matrix has border rank at least 33. The second flattening has an identity submatrix of size 33. -/

namespace MatrixAlgebras.R001076

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 11`
matrix has border rank at least 33. -/
theorem main (F : Type) [Field F] [CharZero F] :
    33 ≤ borderRank (Tensor.matMul (R := F) 2 3 11) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 11)
    (by norm_num)

end MatrixAlgebras.R001076
