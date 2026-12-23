import OpenTanuki.Catalogue.HopcroftKerrSchemes
import OpenTanuki.Catalogue.TwoThreeSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 25` matrix is at most `124`. -/

namespace MatrixAlgebras.R001225

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 25` matrix is at most `124`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 2 3 25) ≤ 124 :=
  le_trans (tensorRank_matMul_add_right_le_of_le tensorRank_matMul_two_three_16_le_zmod2
      (tensorRank_matMul_two_three_le (R := ZMod 2) 9 (by norm_num)))
    (by norm_num)

end MatrixAlgebras.R001225
