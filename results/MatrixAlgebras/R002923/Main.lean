import MatrixAlgebras.R002915.Main

/-! Over the field with three elements, the product of a symmetric and a diagonal-plus-skew 4 × 4 matrix has border rank at most 31. -/

namespace MatrixAlgebras.R002923

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 31. -/
theorem main : borderRank (Tensor.symmetricTimesDiagSkew (R := ZMod 3) 4) ≤ 31 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002915.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide)))

end MatrixAlgebras.R002923
