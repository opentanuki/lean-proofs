import OpenTanuki.Catalogue.MatMulKoszul
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 2` matrix by a `2 × 7` matrix has
border rank at least 21. It is the case `p = 7` of the Koszul bound `3 p` for `⟨2, 2, p⟩`. -/

namespace MatrixAlgebras.R000961

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 2` matrix by a `2 × 7` matrix has
border rank at least 21. -/
theorem main :
    21 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 2 7) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (ZMod 2) 7

end MatrixAlgebras.R000961
