import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Standard.TwoByTwo

/-! Over `𝔽₂`, the border rank of multiplying a `2 × 2` matrix by a `2 × 8` matrix is at most `28`. -/

namespace MatrixAlgebras.R000984

open OpenTanuki

/-- Over `𝔽₂`, the border rank of multiplying a `2 × 2` matrix by a `2 × 8` matrix is at most `28`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 2) 2 2 8) ≤ 28 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_two_two_le (R := ZMod 2) 8) (by norm_num)

end MatrixAlgebras.R000984
