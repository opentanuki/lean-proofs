import HeisenbergLieAlgebras.R004778.Main

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra `𝔥_5` has border rank 4, by
the flattening bound and the decomposition of `HeisenbergLieAlgebras.R004778`. -/

namespace HeisenbergLieAlgebras.R004779

open OpenTanuki

/-- Over the complex numbers, the bracket of `𝔥_5` has border rank 4. -/
theorem main : borderRank (HeisenbergLieAlgebras.R004773.bracketTensor (R := ℂ) 2) = 4 :=
  le_antisymm ((HeisenbergLieAlgebras.R004778.tensorRank_le_2 ℂ).trans' (borderRank_le_tensorRank _))
    (HeisenbergLieAlgebras.R004778.borderRank_ge ℂ)

end HeisenbergLieAlgebras.R004779
