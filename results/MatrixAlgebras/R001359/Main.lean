import OpenTanuki.Catalogue.SelectionFlattening

/-! Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 9`
matrix has border rank at least 27. The second flattening has an identity submatrix of size 27. -/

namespace MatrixAlgebras.R001359

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 3` matrix by a `3 × 9`
matrix has border rank at least 27. -/
theorem main (F : Type) [Field F] [CharZero F] :
    27 ≤ borderRank (Tensor.matMul (R := F) 2 3 9) := by
  simpa using Tensor.le_borderRank_matMul_second (F := F) (m := 2) (n := 3) (p := 9)
    (by norm_num)

end MatrixAlgebras.R001359
