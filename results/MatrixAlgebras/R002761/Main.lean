import MatrixAlgebras.R002755.Main

/-! Over the field with two elements, the product of a symmetric and a zero-diagonal skew-symmetric 3 × 3 matrix has tensor rank at most 11. -/

namespace MatrixAlgebras.R002761

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 11. -/
theorem main : tensorRank (Tensor.symmetricTimesSkew (R := ZMod 2) 3) ≤ 11 :=
  MatrixAlgebras.R002755.rank_le (ZMod 2)

end MatrixAlgebras.R002761
