import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 10`
matrix has border rank at least 30. It is the case `p = 10` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000810

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 10`
matrix has border rank at least 30. -/
theorem main (F : Type) [Field F] [CharZero F] :
    30 ≤ borderRank (Tensor.matMul (R := F) 2 2 10) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 10

end MatrixAlgebras.R000810
