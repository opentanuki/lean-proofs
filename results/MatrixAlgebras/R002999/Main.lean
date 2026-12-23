import MatrixAlgebras.R002993.Main

/-! Over the field with two elements, the product of an upper triangular and a lower triangular 4 × 4 matrix has tensor rank at most 27. -/

namespace MatrixAlgebras.R002999

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 27. -/
theorem main : tensorRank (Tensor.upperTimesLower (R := ZMod 2) 4) ≤ 27 :=
  MatrixAlgebras.R002993.rank_le (ZMod 2)

end MatrixAlgebras.R002999
