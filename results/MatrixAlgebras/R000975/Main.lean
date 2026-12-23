import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 8`
matrix has border rank at least 24. It is the case `p = 8` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000975

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 8`
matrix has border rank at least 24. -/
theorem main (F : Type) [Field F] [CharZero F] :
    24 ≤ borderRank (Tensor.matMul (R := F) 2 2 8) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 8

end MatrixAlgebras.R000975
