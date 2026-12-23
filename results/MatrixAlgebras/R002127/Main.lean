import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the border rank of multiplying a `3 × 4` matrix by a `4 × 4` matrix is at most `40`. -/

namespace MatrixAlgebras.R002127

open OpenTanuki

/-- Over `𝔽₃`, the border rank of multiplying a `3 × 4` matrix by a `4 × 4` matrix is at most `40`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 3) 3 4 4) ≤ 40 :=
  (borderRank_le_tensorRank _).trans <| tensorRank_matMul_threeFourFour_le (R := ZMod 3)

end MatrixAlgebras.R002127
