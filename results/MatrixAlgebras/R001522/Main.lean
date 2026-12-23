import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 7` matrix is at most `46`. -/

namespace MatrixAlgebras.R001522

open OpenTanuki

/-- Over `𝔽₃`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 7` matrix is at most `46`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 3) 2 4 7) ≤ 46 :=
  le_trans (tensorRank_matMul_two_four_le (R := ZMod 3) 1 1) (by norm_num)

end MatrixAlgebras.R001522
