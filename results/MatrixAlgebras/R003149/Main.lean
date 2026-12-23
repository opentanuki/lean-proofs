import MatrixAlgebras.R003137.Main

/-! Over the field with three elements, the product of two symmetric 5 × 5 matrices has tensor rank at most 59. -/

namespace MatrixAlgebras.R003149

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 59. -/
theorem main : tensorRank (Tensor.symmetricTimesSymmetric (R := ZMod 3) 5) ≤ 59 :=
  MatrixAlgebras.R003137.rank_le (ZMod 3)

end MatrixAlgebras.R003149
