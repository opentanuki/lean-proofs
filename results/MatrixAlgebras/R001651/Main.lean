import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.FlipGraphSchemes
import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the border rank of multiplying a `2 × 6` matrix by a `6 × 12` matrix is at most `114`. -/

namespace MatrixAlgebras.R001651

open OpenTanuki

/-- Over `𝔽₃`, the border rank of multiplying a `2 × 6` matrix by a `6 × 12` matrix is at most `114`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 3) 2 6 12) ≤ 114 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_twoSixSix_le (R := ZMod 3))
      (tensorRank_matMul_twoSixSix_le (R := ZMod 3))) (by norm_num)

end MatrixAlgebras.R001651
