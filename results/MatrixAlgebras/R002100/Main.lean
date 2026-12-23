import OpenTanuki.Catalogue.MatMulKoszulDegree

/-! Over every field of characteristic zero, the multiplication of a `3 × 3` matrix by a `3 × 7`
matrix has border rank at least 35. It is the case `p = 7` of the bound `5 p` from a Koszul
flattening of degree two. -/

namespace MatrixAlgebras.R002100

open OpenTanuki

/-- Over every field of characteristic zero, the multiplication of a `3 × 3` matrix by a `3 × 7`
matrix has border rank at least 35. -/
theorem main (F : Type) [Field F] [CharZero F] :
    35 ≤ borderRank (Tensor.matMul (R := F) 3 3 7) := by
  simpa using Tensor.five_mul_le_borderRank_matMul_three_three F 7

end MatrixAlgebras.R002100
