import OpenTanuki.Catalogue.FlipGraphSchemes

/-! Over `𝔽₂`, the tensor rank of `4 × 4` matrix multiplication is at most `47`. -/

namespace MatrixAlgebras.R003540

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of `4 × 4` matrix multiplication is at most `47`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 4 4 4) ≤ 47 :=
  le_trans tensorRank_matMul_zmodFourFourFour_le (by norm_num)

end MatrixAlgebras.R003540
