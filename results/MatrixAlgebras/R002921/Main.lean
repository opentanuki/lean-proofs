import MatrixAlgebras.R002915.Main

/-! Over the field with three elements, the product of a symmetric and a diagonal-plus-skew 4 × 4 matrix has tensor rank at most 31. -/

namespace MatrixAlgebras.R002921

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 31. -/
theorem main : tensorRank (Tensor.symmetricTimesDiagSkew (R := ZMod 3) 4) ≤ 31 :=
  MatrixAlgebras.R002915.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide))

end MatrixAlgebras.R002921
