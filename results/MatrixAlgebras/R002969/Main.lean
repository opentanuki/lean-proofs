import MatrixAlgebras.R002963.Main

/-! Over the field with two elements, the product of an upper triangular 4 × 4 matrix and a dense 4 × 4 matrix has tensor rank at most 34. -/

namespace MatrixAlgebras.R002969

open OpenTanuki

/-- Over the field with two elements, the product has tensor rank at most 34. -/
theorem main : tensorRank (Tensor.upperTimesDense (R := ZMod 2) 4 4) ≤ 34 :=
  MatrixAlgebras.R002963.rank_le (ZMod 2)

end MatrixAlgebras.R002969
