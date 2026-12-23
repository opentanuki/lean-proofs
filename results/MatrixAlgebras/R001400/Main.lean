import OpenTanuki.Catalogue.HopcroftKerrSchemes
import OpenTanuki.Catalogue.TwoThreeSchemes

/-! Over `𝔽₃`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 99` matrix is at most `488`. -/

namespace MatrixAlgebras.R001400

open OpenTanuki

/-- Over `𝔽₃`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 99` matrix is at most `488`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 3) 2 3 99) ≤ 488 :=
  le_trans (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le tensorRank_matMul_two_three_14_le_zmod3
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_14_le_zmod3)
      tensorRank_matMul_two_three_15_le_zmod3)
    (by norm_num)

end MatrixAlgebras.R001400
