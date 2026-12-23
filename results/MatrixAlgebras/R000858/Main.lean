import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 16`
matrix has border rank at least 48. It is the case `p = 16` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000858

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 16`
matrix has border rank at least 48. -/
theorem main (F : Type) [Field F] [CharZero F] :
    48 ≤ borderRank (Tensor.matMul (R := F) 2 2 16) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 16

end MatrixAlgebras.R000858
