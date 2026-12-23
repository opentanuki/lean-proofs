import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 15` matrix is at most `75`. -/

namespace MatrixAlgebras.R001179

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 15` matrix is at most `75`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 2 3 15) ≤ 75 :=
  le_trans (tensorRank_matMul_two_three_le (R := ZMod 2) 15 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001179
