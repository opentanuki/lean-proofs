import OpenTanuki.Catalogue.MatMulKoszul
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `3 × 3` matrix by a `3 × 6` matrix
has border rank at least 24. It is the case `p = 6` of the Koszul bound `4 p` for `⟨3, 3, p⟩`. -/

namespace MatrixAlgebras.R002092

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `3 × 3` matrix by a `3 × 6` matrix
has border rank at least 24. -/
theorem main :
    24 ≤ borderRank (Tensor.matMul (R := ZMod 3) 3 3 6) := by
  simpa using Tensor.four_mul_le_borderRank_matMul_three_three (ZMod 3) 6

end MatrixAlgebras.R002092
