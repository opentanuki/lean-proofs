import OpenTanuki.Catalogue.MatMulKoszulDegree

/-! Over every field of characteristic zero, the multiplication of a `3 × 3` matrix by a `3 × 6`
matrix has border rank at least 30. It is the case `p = 6` of the bound `5 p` from a Koszul
flattening of degree two. -/

namespace MatrixAlgebras.R002075

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `3 × 3` matrix by a `3 × 6`
matrix has border rank at least 30. -/
theorem main (F : Type) [Field F] [CharZero F] :
    30 ≤ borderRank (Tensor.matMul (R := F) 3 3 6) := by
  simpa using Tensor.five_mul_le_borderRank_matMul_three_three F 6

end MatrixAlgebras.R002075
