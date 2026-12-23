import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 9` matrix is at most `45`. -/

namespace MatrixAlgebras.R001367

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 9` matrix is at most `45`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 2 3 9) ≤ 45 :=
  le_trans (tensorRank_matMul_two_three_le (R := ZMod 2) 9 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001367
