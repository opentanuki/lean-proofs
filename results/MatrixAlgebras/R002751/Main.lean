import MatrixAlgebras.R002749.Main

/-! Over the field with two elements, the product of two symmetric 3 × 3 matrices has border rank at most 15. -/

namespace MatrixAlgebras.R002751

open OpenTanuki

/-- Over the field with two elements, the product has border rank at most 15. -/
theorem main : borderRank (Tensor.symmetricTimesSymmetric (R := ZMod 2) 3) ≤ 15 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R002749.rank_le (ZMod 2))

end MatrixAlgebras.R002751
