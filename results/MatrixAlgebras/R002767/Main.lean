import MatrixAlgebras.R002755.Main

/-! Over the field with three elements, the product of a symmetric and a zero-diagonal skew-symmetric 3 × 3 matrix has tensor rank at most 11. -/

namespace MatrixAlgebras.R002767

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 11. -/
theorem main : tensorRank (Tensor.symmetricTimesSkew (R := ZMod 3) 3) ≤ 11 :=
  MatrixAlgebras.R002755.rank_le (ZMod 3)

end MatrixAlgebras.R002767
