import MatrixAlgebras.R002701.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew 3 × 3 matrices has border rank at most 15. -/

namespace MatrixAlgebras.R002709

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 15. -/
theorem main : borderRank (Tensor.diagSkewTimesDiagSkew (R := ZMod 3) 3) ≤ 15 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002701.rank_le (ZMod 3))

end MatrixAlgebras.R002709
