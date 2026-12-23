import OpenTanuki.Catalogue.MatMulKoszul
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of a `4 × 4` matrix by a `4 × 5` matrix has
border rank at least 30. It is the case `p = 5` of the Koszul bound `6 p` for `⟨4, 4, p⟩`. -/

namespace MatrixAlgebras.R002304

open OpenTanuki

/-- Over the field with two elements, the multiplication of a `4 × 4` matrix by a `4 × 5` matrix has
border rank at least 30. -/
theorem main :
    30 ≤ borderRank (Tensor.matMul (R := ZMod 2) 4 4 5) := by
  simpa using Tensor.six_mul_le_borderRank_matMul_four_four (ZMod 2) 5

end MatrixAlgebras.R002304
