import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes
import OpenTanuki.Catalogue.TwoThreeSchemes

/-! Over `𝔽₃`, the border rank of multiplying a `2 × 3` matrix by a `3 × 13` matrix is at most `64`. -/

namespace MatrixAlgebras.R001142

open OpenTanuki

/-- Over `𝔽₃`, the border rank of multiplying a `2 × 3` matrix by a `3 × 13` matrix is at most `64`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 3) 2 3 13) ≤ 64 :=
  (borderRank_le_tensorRank _).trans <| tensorRank_matMul_two_three_13_le_zmod3

end MatrixAlgebras.R001142
