import AlgebrasWithStructureConstants.R003357.Main

/-! Over the complex numbers, multiplication in the two-dimensional algebra with `e₁e₁ = e₁`, `e₁e₂ = e₂`, and the other basis products zero has tensor rank two. -/

namespace AlgebrasWithStructureConstants.R004033

open OpenTanuki

/-- Over the complex numbers, the tensor rank is two. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℂ) AlgebrasWithStructureConstants.R003357.c) = 2 :=
  le_antisymm (AlgebrasWithStructureConstants.R003357.rank_le ℂ) (AlgebrasWithStructureConstants.R003357.le_borderRank.trans (borderRank_le_tensorRank _))

end AlgebrasWithStructureConstants.R004033
