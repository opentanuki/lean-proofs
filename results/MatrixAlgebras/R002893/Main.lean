import MatrixAlgebras.R002885.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew 4 × 4 matrices has border rank at most 33. -/

namespace MatrixAlgebras.R002893

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 33. -/
theorem main : borderRank (Tensor.diagSkewTimesDiagSkew (R := ZMod 3) 4) ≤ 33 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002885.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide)))

end MatrixAlgebras.R002893
