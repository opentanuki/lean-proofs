import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 10` matrix is at most `50`. -/

namespace MatrixAlgebras.R001059

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 10` matrix is at most `50`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 2 3 10) ≤ 50 :=
  le_trans (tensorRank_matMul_two_three_le (R := ZMod 2) 10 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001059
