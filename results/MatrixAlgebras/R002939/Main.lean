import MatrixAlgebras.R002927.Main

/-! Over the field with three elements, the product of two symmetric 4 × 4 matrices has tensor rank at most 30. -/

namespace MatrixAlgebras.R002939

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 30. -/
theorem main : tensorRank (Tensor.symmetricTimesSymmetric (R := ZMod 3) 4) ≤ 30 :=
  MatrixAlgebras.R002927.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide))

end MatrixAlgebras.R002939
