import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes
import OpenTanuki.Catalogue.TwoThreeSchemes

/-! Over `𝔽₃`, the border rank of multiplying a `2 × 3` matrix by a `3 × 14` matrix is at most `69`. -/

namespace MatrixAlgebras.R001165

open OpenTanuki

/-- Over `𝔽₃`, the border rank of multiplying a `2 × 3` matrix by a `3 × 14` matrix is at most `69`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 3) 2 3 14) ≤ 69 :=
  (borderRank_le_tensorRank _).trans <| tensorRank_matMul_two_three_14_le_zmod3

end MatrixAlgebras.R001165
