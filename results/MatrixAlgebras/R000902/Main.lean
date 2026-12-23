import OpenTanuki.Catalogue.MatMulKoszul
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `2 × 2` matrix by a `2 × 4` matrix
has border rank at least 12. It is the case `p = 4` of the Koszul bound `3 p` for `⟨2, 2, p⟩`. -/

namespace MatrixAlgebras.R000902

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `2 × 2` matrix by a `2 × 4` matrix
has border rank at least 12. -/
theorem main :
    12 ≤ borderRank (Tensor.matMul (R := ZMod 3) 2 2 4) := by
  simpa using Tensor.three_mul_le_borderRank_matMul_two_two (ZMod 3) 4

end MatrixAlgebras.R000902
