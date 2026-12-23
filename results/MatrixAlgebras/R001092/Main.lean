import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 11` matrix is at most `55`. -/

namespace MatrixAlgebras.R001092

open OpenTanuki

/-- Over `𝔽₃`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 11` matrix is at most `55`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 3) 2 3 11) ≤ 55 :=
  le_trans (tensorRank_matMul_two_three_le (R := ZMod 3) 11 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001092
