import MatrixAlgebras.R003011.Main

/-! Over the field with three elements, the product of an upper triangular and a symmetric 4 × 4 matrix has tensor rank at most 28. -/

namespace MatrixAlgebras.R003023

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 28. -/
theorem main : tensorRank (Tensor.upperTimesSymmetric (R := ZMod 3) 4) ≤ 28 :=
  MatrixAlgebras.R003011.rank_le (ZMod 3) (isUnit_iff_ne_zero.mpr (by decide))

end MatrixAlgebras.R003023
