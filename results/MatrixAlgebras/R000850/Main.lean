import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 15`
matrix has border rank at least 45. It is the case `p = 15` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000850

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 15`
matrix has border rank at least 45. -/
theorem main (F : Type) [Field F] [CharZero F] :
    45 ≤ borderRank (Tensor.matMul (R := F) 2 2 15) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 15

end MatrixAlgebras.R000850
