import HeisenbergLieAlgebras.R004773.Main

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra `𝔥_3` has border rank 2, by
the flattening bound and the decomposition of `HeisenbergLieAlgebras.R004773`. -/

namespace HeisenbergLieAlgebras.R004774

open OpenTanuki

/-- Over the complex numbers, the bracket of `𝔥_3` has border rank 2. -/
theorem main : borderRank (HeisenbergLieAlgebras.R004773.bracketTensor (R := ℂ) 1) = 2 :=
  le_antisymm ((HeisenbergLieAlgebras.R004773.tensorRank_le_1 ℂ).trans' (borderRank_le_tensorRank _))
    (HeisenbergLieAlgebras.R004773.borderRank_ge ℂ)

end HeisenbergLieAlgebras.R004774
