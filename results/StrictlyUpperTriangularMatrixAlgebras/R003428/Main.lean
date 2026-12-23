import StrictlyUpperTriangularMatrixAlgebras.R003427.Main

/-! Over the complex numbers, multiplication of strictly upper triangular `4 × 4` matrices has
border rank four. -/

namespace StrictlyUpperTriangularMatrixAlgebras.R003428

open OpenTanuki

/-- Over the complex numbers, the border rank is four. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) StrictlyUpperTriangularMatrixAlgebras.R003427.c) = 4 :=
  le_antisymm ((borderRank_le_tensorRank _).trans (StrictlyUpperTriangularMatrixAlgebras.R003427.rank_le ℂ))
    StrictlyUpperTriangularMatrixAlgebras.R003427.le_borderRank

end StrictlyUpperTriangularMatrixAlgebras.R003428
