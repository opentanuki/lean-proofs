import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 12`
matrix has border rank at least 36. It is the case `p = 12` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000826

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 12`
matrix has border rank at least 36. -/
theorem main (F : Type) [Field F] [CharZero F] :
    36 ≤ borderRank (Tensor.matMul (R := F) 2 2 12) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 12

end MatrixAlgebras.R000826
