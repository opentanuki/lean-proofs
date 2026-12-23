import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the border rank of multiplying a `2 × 4` matrix by a `4 × 4` matrix is at most `26`. -/

namespace MatrixAlgebras.R001444

open OpenTanuki

/-- Over `𝔽₂`, the border rank of multiplying a `2 × 4` matrix by a `4 × 4` matrix is at most `26`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 2) 2 4 4) ≤ 26 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_two_four_le (R := ZMod 2) 1 0) (by norm_num)

end MatrixAlgebras.R001444
