import AlgebrasWithStructureConstants.R003362.Main

/-! Over the complex numbers, multiplication in the two-dimensional algebra with `e₁e₁ = e₁`, `e₂e₁ = e₂`, and the other basis products zero has border rank two. -/

namespace AlgebrasWithStructureConstants.R004039

open OpenTanuki

/-- Over the complex numbers, the border rank is two. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) AlgebrasWithStructureConstants.R003362.c) = 2 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (AlgebrasWithStructureConstants.R003362.rank_le ℂ)) AlgebrasWithStructureConstants.R003362.le_borderRank

end AlgebrasWithStructureConstants.R004039
