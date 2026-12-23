import SpecialLinearLieAlgebras.R004818.Main

/-! Over the complex numbers, the bracket of `𝔰𝔩₂` in the basis of the matrices `E₁₂`, `E₂₁`, `H₁ = E₁₁ − E₂₂` has border rank
five. -/

namespace SpecialLinearLieAlgebras.R004819

open OpenTanuki

/-- Over the complex numbers, the border rank is five. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) SpecialLinearLieAlgebras.R004818.c) = 5 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (SpecialLinearLieAlgebras.R004818.rank_le ℂ (isUnit_iff_ne_zero.mpr (by norm_num))))
    (SpecialLinearLieAlgebras.R004818.le_borderRank ℂ)

end SpecialLinearLieAlgebras.R004819
