import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 11`
matrix has border rank at least 33. It is the case `p = 11` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000818

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 11`
matrix has border rank at least 33. -/
theorem main (F : Type) [Field F] [CharZero F] :
    33 ≤ borderRank (Tensor.matMul (R := F) 2 2 11) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 11

end MatrixAlgebras.R000818
