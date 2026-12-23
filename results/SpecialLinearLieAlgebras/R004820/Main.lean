import SpecialLinearLieAlgebras.R004818.Main

/-! Over the real numbers, the bracket of `𝔰𝔩₂` in the basis of the matrices `E₁₂`, `E₂₁`, `H₁ = E₁₁ − E₂₂` has tensor rank
five. -/

namespace SpecialLinearLieAlgebras.R004820

open OpenTanuki

/-- Over the real numbers, the tensor rank is five. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℝ) SpecialLinearLieAlgebras.R004818.c) = 5 :=
  le_antisymm (SpecialLinearLieAlgebras.R004818.rank_le ℝ (isUnit_iff_ne_zero.mpr (by norm_num)))
    ((SpecialLinearLieAlgebras.R004818.le_borderRank ℝ).trans (borderRank_le_tensorRank _))

end SpecialLinearLieAlgebras.R004820
