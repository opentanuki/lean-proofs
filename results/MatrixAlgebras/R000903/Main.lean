import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Standard.TwoByTwo

/-! Over `𝔽₃`, the border rank of multiplying a `2 × 2` matrix by a `2 × 4` matrix is at most `14`. -/

namespace MatrixAlgebras.R000903

open OpenTanuki

/-- Over `𝔽₃`, the border rank of multiplying a `2 × 2` matrix by a `2 × 4` matrix is at most `14`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 3) 2 2 4) ≤ 14 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_two_two_le (R := ZMod 3) 4) (by norm_num)

end MatrixAlgebras.R000903
