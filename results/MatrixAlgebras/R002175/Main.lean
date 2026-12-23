import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the tensor rank of multiplying a `3 × 4` matrix by a `4 × 6` matrix is at most `60`. -/

namespace MatrixAlgebras.R002175

open OpenTanuki

/-- Over `𝔽₃`, the tensor rank of multiplying a `3 × 4` matrix by a `4 × 6` matrix is at most `60`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 3) 3 4 6) ≤ 60 :=
  tensorRank_matMul_threeFourSix_le (R := ZMod 3)

end MatrixAlgebras.R002175
