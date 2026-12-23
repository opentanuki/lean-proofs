import FreeNilpotentLieAlgebras.R004240.Main

/-! Over the complex numbers, the bracket of the free nilpotent Lie algebra of class four on two
generators has border rank at most eleven. -/

namespace FreeNilpotentLieAlgebras.R004242

open OpenTanuki

/-- Over the complex numbers, the border rank is at most eleven. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) FreeNilpotentLieAlgebras.R004240.c) ≤ 11 :=
  (borderRank_le_tensorRank _).trans FreeNilpotentLieAlgebras.R004240.main

end FreeNilpotentLieAlgebras.R004242
