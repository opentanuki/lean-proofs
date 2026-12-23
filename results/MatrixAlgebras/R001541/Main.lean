import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over `𝔽₂`, the border rank of multiplying a `2 × 4` matrix by a `4 × 8` matrix is at most `52`. -/

namespace MatrixAlgebras.R001541

open OpenTanuki

/-- Over `𝔽₂`, the border rank of multiplying a `2 × 4` matrix by a `4 × 8` matrix is at most `52`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 2) 2 4 8) ≤ 52 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_two_four_le (R := ZMod 2) 2 0) (by norm_num)

end MatrixAlgebras.R001541
