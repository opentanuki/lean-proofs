import OpenTanuki.Catalogue.FlipGraphSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 5` matrix is at most `33`. -/

namespace MatrixAlgebras.R001465

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 5` matrix is at most `33`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 2 4 5) ≤ 33 :=
  le_trans (tensorRank_matMul_twoFourFive_le (R := ZMod 2)) (by norm_num)

end MatrixAlgebras.R001465
