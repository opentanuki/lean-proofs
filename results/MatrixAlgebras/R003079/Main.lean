import MatrixAlgebras.R003065.Main

/-! Over the field with three elements, the product of two zero-diagonal skew-symmetric 4 × 4 matrices has border rank at most 20. -/

namespace MatrixAlgebras.R003079

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 20. -/
theorem main : borderRank (Tensor.skewTimesSkew (R := ZMod 3) 4) ≤ 20 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R003065.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide)))

end MatrixAlgebras.R003079
