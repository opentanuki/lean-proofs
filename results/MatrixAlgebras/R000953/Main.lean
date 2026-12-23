import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 7`
matrix has border rank at least 21. It is the case `p = 7` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000953

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 7`
matrix has border rank at least 21. -/
theorem main (F : Type) [Field F] [CharZero F] :
    21 ≤ borderRank (Tensor.matMul (R := F) 2 2 7) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 7

end MatrixAlgebras.R000953
