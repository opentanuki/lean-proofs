import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 9`
matrix has border rank at least 27. It is the case `p = 9` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000997

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 9`
matrix has border rank at least 27. -/
theorem main (F : Type) [Field F] [CharZero F] :
    27 ≤ borderRank (Tensor.matMul (R := F) 2 2 9) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 9

end MatrixAlgebras.R000997
