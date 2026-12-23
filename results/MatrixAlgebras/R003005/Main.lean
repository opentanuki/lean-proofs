import MatrixAlgebras.R002993.Main

/-! Over the field with three elements, the product of an upper triangular and a lower triangular 4 × 4 matrix has tensor rank at most 27. -/

namespace MatrixAlgebras.R003005

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 27. -/
theorem main : tensorRank (Tensor.upperTimesLower (R := ZMod 3) 4) ≤ 27 :=
  MatrixAlgebras.R002993.rank_le (ZMod 3)

end MatrixAlgebras.R003005
