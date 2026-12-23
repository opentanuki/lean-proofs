import HeisenbergLieAlgebras.R004783.Main

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra `𝔥_7` has border rank 6, by
the flattening bound and the decomposition of `HeisenbergLieAlgebras.R004783`. -/

namespace HeisenbergLieAlgebras.R004784

open OpenTanuki

/-- Over the complex numbers, the bracket of `𝔥_7` has border rank 6. -/
theorem main : borderRank (HeisenbergLieAlgebras.R004773.bracketTensor (R := ℂ) 3) = 6 :=
  le_antisymm ((HeisenbergLieAlgebras.R004783.tensorRank_le_3 ℂ).trans' (borderRank_le_tensorRank _))
    (HeisenbergLieAlgebras.R004783.borderRank_ge ℂ)

end HeisenbergLieAlgebras.R004784
