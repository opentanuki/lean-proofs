import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the tensor rank of multiplying a `3 × 4` matrix by a `4 × 4` matrix is at most `40`. -/

namespace MatrixAlgebras.R002117

open OpenTanuki

/-- Over `𝔽₂`, the tensor rank of multiplying a `3 × 4` matrix by a `4 × 4` matrix is at most `40`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 2) 3 4 4) ≤ 40 :=
  tensorRank_matMul_threeFourFour_le (R := ZMod 2)

end MatrixAlgebras.R002117
