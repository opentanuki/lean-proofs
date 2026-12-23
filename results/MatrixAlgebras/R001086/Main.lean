import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the border rank of multiplying a `2 × 3` matrix by a `3 × 11` matrix is at most `55`. -/

namespace MatrixAlgebras.R001086

open OpenTanuki

/-- Over `𝔽₂`, the border rank of multiplying a `2 × 3` matrix by a `3 × 11` matrix is at most `55`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 2) 2 3 11) ≤ 55 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_two_three_le (R := ZMod 2) 11 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001086
