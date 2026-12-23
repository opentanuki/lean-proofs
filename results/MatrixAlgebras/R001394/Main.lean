import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes
import OpenTanuki.Catalogue.TwoThreeSchemes

/-! Over `𝔽₂`, the border rank of multiplying a `2 × 3` matrix by a `3 × 99` matrix is at most `489`. -/

namespace MatrixAlgebras.R001394

open OpenTanuki

/-- Over `𝔽₂`, the border rank of multiplying a `2 × 3` matrix by a `3 × 99` matrix is at most `489`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 2) 2 3 99) ≤ 489 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le tensorRank_matMul_two_three_16_le_zmod2
      tensorRank_matMul_two_three_16_le_zmod2)
      tensorRank_matMul_two_three_16_le_zmod2)
      tensorRank_matMul_two_three_16_le_zmod2)
      tensorRank_matMul_two_three_16_le_zmod2)
      tensorRank_matMul_two_three_16_le_zmod2)
      (tensorRank_matMul_two_three_le (R := ZMod 2) 3 (by norm_num)))
    (by norm_num)

end MatrixAlgebras.R001394
