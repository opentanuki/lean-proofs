import AlgebrasWithStructureConstants.R003357.Main

/-! Over the complex numbers, multiplication in the two-dimensional algebra with `e₁e₁ = e₁`, `e₁e₂ = e₂`, and the other basis products zero has border rank two. -/

namespace AlgebrasWithStructureConstants.R004034

open OpenTanuki

/-- Over the complex numbers, the border rank is two. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) AlgebrasWithStructureConstants.R003357.c) = 2 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (AlgebrasWithStructureConstants.R003357.rank_le ℂ)) AlgebrasWithStructureConstants.R003357.le_borderRank

end AlgebrasWithStructureConstants.R004034
