import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Border.Basic
import OpenTanuki.Catalogue.FlipGraphSchemes

/-! Over `𝔽₂`, the border rank of multiplying a `2 × 4` matrix by a `4 × 5` matrix is at most `33`. -/

namespace MatrixAlgebras.R001467

open OpenTanuki

/-- Over `𝔽₂`, the border rank of multiplying a `2 × 4` matrix by a `4 × 5` matrix is at most `33`. -/
theorem main :
    borderRank (Tensor.matMul (R := ZMod 2) 2 4 5) ≤ 33 :=
  (borderRank_le_tensorRank _).trans <| le_trans (tensorRank_matMul_twoFourFive_le (R := ZMod 2)) (by norm_num)

end MatrixAlgebras.R001467
