import PreprojectiveAlgebrasTypeA.R004269.Main

/-! Over the complex numbers, multiplication in `Π(A₃)` has border rank at most twenty-one. -/

namespace PreprojectiveAlgebrasTypeA.R004271

open OpenTanuki

/-- Over the complex numbers, the border rank is at most twenty-one. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) PreprojectiveAlgebrasTypeA.R004269.c) ≤ 21 :=
  (borderRank_le_tensorRank _).trans (PreprojectiveAlgebrasTypeA.R004269.rank_le ℂ)

end PreprojectiveAlgebrasTypeA.R004271
