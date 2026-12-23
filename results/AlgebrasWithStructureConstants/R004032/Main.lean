import AlgebrasWithStructureConstants.R004031.Main

/-! Over the complex numbers, multiplication in the nilpotent algebra `NA⁵₁₀(1,2)` with `e₁e₂ = e₂e₁ = e₃e₄ = e₅`, `e₄e₃ = 2e₅`, and the other basis products zero has border rank four. -/

namespace AlgebrasWithStructureConstants.R004032

open OpenTanuki

/-- Over the complex numbers, the border rank is four. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) AlgebrasWithStructureConstants.R004031.c) = 4 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (AlgebrasWithStructureConstants.R004031.rank_le ℂ)) AlgebrasWithStructureConstants.R004031.le_borderRank

end AlgebrasWithStructureConstants.R004032
