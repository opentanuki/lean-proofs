import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 13` matrix is at most `65`. -/

namespace MatrixAlgebras.R001133

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 13` matrix is at most `65`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 2 3 13) ≤ 65 :=
  le_trans (tensorRank_matMul_two_three_le (R := ZMod 2) 13 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001133
