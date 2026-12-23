import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 14` matrix is at most `70`. -/

namespace MatrixAlgebras.R001156

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 14` matrix is at most `70`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 2 3 14) ≤ 70 :=
  le_trans (tensorRank_matMul_two_three_le (R := ZMod 2) 14 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001156
