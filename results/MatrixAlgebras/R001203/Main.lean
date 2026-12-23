import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes
import OpenTanuki.Catalogue.TwoThreeSchemes

/-! Over `𝔽₂`, the border rank of multiplying a `2 × 3` matrix by a `3 × 16` matrix is at most `79`. -/

namespace MatrixAlgebras.R001203

open OpenTanuki

/-- Over `𝔽₂`, the border rank of multiplying a `2 × 3` matrix by a `3 × 16` matrix is at most `79`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 2) 2 3 16) ≤ 79 :=
  (borderRank_le_tensorRank _).trans <| tensorRank_matMul_two_three_16_le_zmod2

end MatrixAlgebras.R001203
