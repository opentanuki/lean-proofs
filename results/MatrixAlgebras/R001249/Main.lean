import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the border rank of multiplying a `2 × 3` matrix by a `3 × 3` matrix is at most `15`. -/

namespace MatrixAlgebras.R001249

open OpenTanuki

/-- Over `𝔽₃`, the border rank of multiplying a `2 × 3` matrix by a `3 × 3` matrix is at most `15`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 3) 2 3 3) ≤ 15 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_two_three_le (R := ZMod 3) 3 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001249
