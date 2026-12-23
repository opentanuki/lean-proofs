import OrthogonalLieAlgebras.R004480.Main

/-! Over the complex numbers, the bracket of `𝔰𝔬₃` in the basis of the matrices `A₁₂ = E₁₂ − E₂₁`, `A₁₃ = E₁₃ − E₃₁`, `A₂₃ = E₂₃ − E₃₂` has border rank
five. -/

namespace OrthogonalLieAlgebras.R004483

open OpenTanuki

/-- Over the complex numbers, the border rank is five. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) OrthogonalLieAlgebras.R004480.c) = 5 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (OrthogonalLieAlgebras.R004480.rank_le ℂ (isUnit_iff_ne_zero.mpr (by norm_num))))
    (OrthogonalLieAlgebras.R004480.le_borderRank ℂ)

end OrthogonalLieAlgebras.R004483
