import MatrixAlgebras.R002833.Main

/-! Over the field with three elements, the product of an upper triangular and a zero-diagonal skew-symmetric 3 × 3 matrix has border rank at most 10. -/

namespace MatrixAlgebras.R002847

open OpenTanuki

/-- Over the field with three elements, the product has border rank at most 10. -/
theorem main : borderRank (Tensor.upperTimesSkew (R := ZMod 3) 3) ≤ 10 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002833.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide)))

end MatrixAlgebras.R002847
