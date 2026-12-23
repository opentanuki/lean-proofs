import OpenTanuki.Catalogue.MatMulKoszul
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `3 × 3` matrix by a `3 × 5` matrix has
border rank at least 20. It is the case `p = 5` of the Koszul bound `4 p` for `⟨3, 3, p⟩`. -/

namespace MatrixAlgebras.R002059

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `3 × 3` matrix by a `3 × 5` matrix has
border rank at least 20. -/
theorem main :
    20 ≤ borderRank (Tensor.matMul (R := ZMod 2) 3 3 5) := by
  simpa using Tensor.four_mul_le_borderRank_matMul_three_three (ZMod 2) 5

end MatrixAlgebras.R002059
