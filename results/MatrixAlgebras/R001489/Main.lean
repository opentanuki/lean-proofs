import OpenTanuki.Catalogue.FlipGraphSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 6` matrix is at most `39`. -/

namespace MatrixAlgebras.R001489

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 6` matrix is at most `39`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 2 4 6) ≤ 39 :=
  le_trans tensorRank_matMul_zmodTwoFourSix_le (by norm_num)

end MatrixAlgebras.R001489
