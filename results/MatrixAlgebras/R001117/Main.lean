import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 12` matrix is at most `60`. -/

namespace MatrixAlgebras.R001117

open OpenTanuki

/-- Over `𝔽₃`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 12` matrix is at most `60`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 3) 2 3 12) ≤ 60 :=
  le_trans (tensorRank_matMul_two_three_le (R := ZMod 3) 12 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001117
