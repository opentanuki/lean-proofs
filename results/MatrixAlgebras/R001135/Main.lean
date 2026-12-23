import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the border rank of multiplying a `2 × 3` matrix by a `3 × 13` matrix is at most `65`. -/

namespace MatrixAlgebras.R001135

open OpenTanuki

/-- Over `𝔽₂`, the border rank of multiplying a `2 × 3` matrix by a `3 × 13` matrix is at most `65`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 2) 2 3 13) ≤ 65 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_two_three_le (R := ZMod 2) 13 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001135
