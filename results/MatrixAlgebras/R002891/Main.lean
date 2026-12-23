import MatrixAlgebras.R002885.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew 4 × 4 matrices has tensor rank at most 33. -/

namespace MatrixAlgebras.R002891

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 33. -/
theorem main : tensorRank (Tensor.diagSkewTimesDiagSkew (R := ZMod 3) 4) ≤ 33 :=
  MatrixAlgebras.R002885.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide))

end MatrixAlgebras.R002891
