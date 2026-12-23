import SpecialLinearLieAlgebras.R004818.Main

/-! Over the real numbers, the bracket of `𝔰𝔩₂` in the basis of the matrices `E₁₂`, `E₂₁`, `H₁ = E₁₁ − E₂₂` has border rank
five. -/

namespace SpecialLinearLieAlgebras.R004821

open OpenTanuki

/-- Over the real numbers, the border rank is five. -/
theorem main : borderRank (Tensor.structureConstants (R := ℝ) SpecialLinearLieAlgebras.R004818.c) = 5 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (SpecialLinearLieAlgebras.R004818.rank_le ℝ (isUnit_iff_ne_zero.mpr (by norm_num))))
    (SpecialLinearLieAlgebras.R004818.le_borderRank ℝ)

end SpecialLinearLieAlgebras.R004821
