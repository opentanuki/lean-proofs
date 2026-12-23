import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 11` matrix is at most `55`. -/

namespace MatrixAlgebras.R001084

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 11` matrix is at most `55`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 2 3 11) ≤ 55 :=
  le_trans (tensorRank_matMul_two_three_le (R := ZMod 2) 11 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001084
