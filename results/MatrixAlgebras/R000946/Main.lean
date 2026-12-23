import OpenTanuki.Catalogue.MatMulKoszul
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 2` matrix by a `2 × 6` matrix
has border rank at least 18. It is the case `p = 6` of the Koszul bound `3 p` for `⟨2, 2, p⟩`. -/

namespace MatrixAlgebras.R000946

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 2` matrix by a `2 × 6` matrix
has border rank at least 18. -/
theorem main :
    18 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 2 6) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (ZMod 3) 6

end MatrixAlgebras.R000946
