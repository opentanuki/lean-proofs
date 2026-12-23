import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 6`
matrix has border rank at least 18. It is the case `p = 6` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000931

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 6`
matrix has border rank at least 18. -/
theorem main (F : Type) [Field F] [CharZero F] :
    18 ≤ borderRank (Tensor.matMul (R := F) 2 2 6) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 6

end MatrixAlgebras.R000931
