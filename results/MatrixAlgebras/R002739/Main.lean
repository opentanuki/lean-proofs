import MatrixAlgebras.R002731.Main

/-! Over the field with three elements, the product of a symmetric and a diagonal-plus-skew 3 × 3 matrix has border rank at most 14. -/

namespace MatrixAlgebras.R002739

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 14. -/
theorem main : borderRank (Tensor.symmetricTimesDiagSkew (R := ZMod 3) 3) ≤ 14 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002731.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide)))

end MatrixAlgebras.R002739
