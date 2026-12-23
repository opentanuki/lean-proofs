import OpenTanuki.Catalogue.MatMulKoszul
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the multiplication of a `4 × 4` matrix by a `4 × 6` matrix
has border rank at least 36. It is the case `p = 6` of the Koszul bound `6 p` for `⟨4, 4, p⟩`. -/

namespace MatrixAlgebras.R002337

open OpenTanuki

/-- Over the field with three elements, the multiplication of a `4 × 4` matrix by a `4 × 6` matrix
has border rank at least 36. -/
theorem main :
    36 ≤ borderRank (Tensor.matMul (R := ZMod 3) 4 4 6) := by
  simpa using Tensor.six_mul_le_borderRank_matMul_four_four (ZMod 3) 6

end MatrixAlgebras.R002337
