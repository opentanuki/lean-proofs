import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes
import OpenTanuki.Catalogue.TwoThreeSchemes

/-! Over `𝔽₃`, the border rank of multiplying a `2 × 3` matrix by a `3 × 99` matrix is at most `488`. -/

namespace MatrixAlgebras.R001402

open OpenTanuki

/-- Over `𝔽₃`, the border rank of multiplying a `2 × 3` matrix by a `3 × 99` matrix is at most `488`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 3) 2 3 99) ≤ 488 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le tensorRank_matMul_two_three_14_le_zmod3
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_15_le_zmod3)
    (by norm_num)

end MatrixAlgebras.R001402
