import OpenTanuki.Catalogue.FlipGraphSchemes
import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the tensor rank of multiplying a `2 × 6` matrix by a `6 × 12` matrix is at most `114`. -/

namespace MatrixAlgebras.R001649

open OpenTanuki

/-- Over `𝔽₃`, the tensor rank of multiplying a `2 × 6` matrix by a `6 × 12` matrix is at most `114`. -/
theorem main :
    tensorRank (Tensor.matMul (R := ZMod 3) 2 6 12) ≤ 114 :=
  le_trans (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_twoSixSix_le (R := ZMod 3))
      (tensorRank_matMul_twoSixSix_le (R := ZMod 3))) (by norm_num)

end MatrixAlgebras.R001649
