import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 5`
matrix has border rank at least 15. It is the case `p = 5` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000909

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 5`
matrix has border rank at least 15. -/
theorem main (F : Type) [Field F] [CharZero F] :
    15 ≤ borderRank (Tensor.matMul (R := F) 2 2 5) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 5

end MatrixAlgebras.R000909
