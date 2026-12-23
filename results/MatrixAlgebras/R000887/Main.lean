import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 4`
matrix has border rank at least 12. It is the case `p = 4` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000887

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 4`
matrix has border rank at least 12. -/
theorem main (F : Type) [Field F] [CharZero F] :
    12 ≤ borderRank (Tensor.matMul (R := F) 2 2 4) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 4

end MatrixAlgebras.R000887
