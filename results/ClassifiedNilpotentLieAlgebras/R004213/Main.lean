import ClassifiedNilpotentLieAlgebras.R004211.Main

/-! Over the complex numbers, the bracket of the filiform Lie algebra `L₅,₆` has border rank at
most seven. -/

namespace ClassifiedNilpotentLieAlgebras.R004213

open OpenTanuki

/-- Over the complex numbers, the border rank is at most seven. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) ClassifiedNilpotentLieAlgebras.R004211.c) ≤ 7 :=
  (borderRank_le_tensorRank _).trans (ClassifiedNilpotentLieAlgebras.R004211.main)

end ClassifiedNilpotentLieAlgebras.R004213
