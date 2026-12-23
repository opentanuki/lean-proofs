import MatrixAlgebras.R002927.Main

/-! Over the field with three elements, the product of two symmetric 4 × 4 matrices has border rank at most 30. -/

namespace MatrixAlgebras.R002941

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 30. -/
theorem main : borderRank (Tensor.symmetricTimesSymmetric (R := ZMod 3) 4) ≤ 30 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002927.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide)))

end MatrixAlgebras.R002941
