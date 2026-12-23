import BeilinsonAlgebras.R004336.Main

/-! Over the complex numbers, multiplication in `B(2, 2)` has border rank at most twenty. -/

namespace BeilinsonAlgebras.R004338

open OpenTanuki

/-- Over the complex numbers, the border rank is at most twenty. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) BeilinsonAlgebras.R004336.c) ≤ 20 :=
  (borderRank_le_tensorRank _).trans (BeilinsonAlgebras.R004336.rank_le ℂ)

end BeilinsonAlgebras.R004338
