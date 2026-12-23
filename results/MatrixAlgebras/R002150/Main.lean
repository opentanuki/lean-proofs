import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the tensor rank of multiplying a `3 × 4` matrix by a `4 × 5` matrix is at most `50`. -/

namespace MatrixAlgebras.R002150

open OpenTanuki

/-- Over `𝔽₃`, the tensor rank of multiplying a `3 × 4` matrix by a `4 × 5` matrix is at most `50`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 3) 3 4 5) ≤ 50 :=
  tensorRank_matMul_threeFourFive_le (R := ZMod 3)

end MatrixAlgebras.R002150
