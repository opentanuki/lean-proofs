import MatrixAlgebras.R002713.Main

/-! Over the field with two elements, the product of a symmetric 3 × 3 matrix and a dense 3 × 3 matrix has border rank at most 18. -/

namespace MatrixAlgebras.R002721

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 18. -/
theorem main : borderRank (Tensor.symmetricTimesDense (R := ZMod 2) 3 3) ≤ 18 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002713.rank_le (ZMod 2))

end MatrixAlgebras.R002721
