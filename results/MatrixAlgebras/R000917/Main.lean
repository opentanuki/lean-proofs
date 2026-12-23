import OpenTanuki.Catalogue.MatMulKoszul
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `2 × 2` matrix by a `2 × 5` matrix has
border rank at least 15. It is the case `p = 5` of the Koszul bound `3 p` for `⟨2, 2, p⟩`. -/

namespace MatrixAlgebras.R000917

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `2 × 2` matrix by a `2 × 5` matrix has
border rank at least 15. -/
theorem main :
    15 ≤ borderRank (Tensor.matMul (R := ZMod 2) 2 2 5) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (ZMod 2) 5

end MatrixAlgebras.R000917
