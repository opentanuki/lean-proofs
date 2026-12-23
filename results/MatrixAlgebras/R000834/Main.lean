import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 13`
matrix has border rank at least 39. It is the case `p = 13` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000834

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 13`
matrix has border rank at least 39. -/
theorem main (F : Type) [Field F] [CharZero F] :
    39 ≤ borderRank (Tensor.matMul (R := F) 2 2 13) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 13

end MatrixAlgebras.R000834
