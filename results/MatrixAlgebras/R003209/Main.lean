import MatrixAlgebras.R003203.Main

/-! Over the field with two elements, the product of an upper triangular and a lower triangular 5 × 5 matrix has tensor rank at most 47. -/

namespace MatrixAlgebras.R003209

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 47. -/
theorem main : tensorRank (Tensor.upperTimesLower (R := ZMod 2) 5) ≤ 47 :=
  MatrixAlgebras.R003203.rank_le (ZMod 2)

end MatrixAlgebras.R003209
