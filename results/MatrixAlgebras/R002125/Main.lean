import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the tensor rank of multiplying a `3 × 4` matrix by a `4 × 4` matrix is at most `40`. -/

namespace MatrixAlgebras.R002125

open OpenTanuki

/-- Over `𝔽₃`, the tensor rank of multiplying a `3 × 4` matrix by a `4 × 4` matrix is at most `40`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 3) 3 4 4) ≤ 40 :=
  tensorRank_matMul_threeFourFour_le (R := ZMod 3)

end MatrixAlgebras.R002125
