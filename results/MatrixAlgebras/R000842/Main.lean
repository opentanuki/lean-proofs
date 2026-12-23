import OpenTanuki.Catalogue.MatMulKoszul

/-! Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 14`
matrix has border rank at least 42. It is the case `p = 14` of the Koszul bound `3 p` for `⟨2, 2,
p⟩`. -/

namespace MatrixAlgebras.R000842

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `2 × 2` matrix by a `2 × 14`
matrix has border rank at least 42. -/
theorem main (F : Type) [Field F] [CharZero F] :
    42 ≤ borderRank (Tensor.matMul (R := F) 2 2 14) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (F) 14

end MatrixAlgebras.R000842
