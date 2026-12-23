import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₃`, the border rank of multiplying a `2 × 4` matrix by a `4 × 7` matrix is at most `46`. -/

namespace MatrixAlgebras.R001524

open OpenTanuki

/-- Over `𝔽₃`, the border rank of multiplying a `2 × 4` matrix by a `4 × 7` matrix is at most `46`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 3) 2 4 7) ≤ 46 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_two_four_le (R := ZMod 3) 1 1) (by norm_num)

end MatrixAlgebras.R001524
