import MatrixAlgebras.R002713.Main

/-! Over the field with three elements, the product of a symmetric 3 × 3 matrix and a dense 3 × 3 matrix has tensor rank at most 18. -/

namespace MatrixAlgebras.R002725

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 18. -/
theorem main : tensorRank (Tensor.symmetricTimesDense (R := ZMod 3) 3 3) ≤ 18 :=
  MatrixAlgebras.R002713.rank_le (ZMod 3)

end MatrixAlgebras.R002725
