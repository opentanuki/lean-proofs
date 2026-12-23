import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.FlipGraphSchemes

/-! Over `𝔽₂`, the border rank of multiplying a `2 × 4` matrix by a `4 × 6` matrix is at most `39`. -/

namespace MatrixAlgebras.R001491

open OpenTanuki

/-- Over `𝔽₂`, the border rank of multiplying a `2 × 4` matrix by a `4 × 6` matrix is at most `39`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 2) 2 4 6) ≤ 39 :=
  (borderRank_le_tensorRank _).trans <| le_trans tensorRank_matMul_zmodTwoFourSix_le (by norm_num)

end MatrixAlgebras.R001491
