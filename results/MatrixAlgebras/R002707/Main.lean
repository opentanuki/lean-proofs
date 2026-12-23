import MatrixAlgebras.R002701.Main

/-! Over the field with three elements, the product of two diagonal-plus-skew 3 × 3 matrices has tensor rank at most 15. -/

namespace MatrixAlgebras.R002707

open OpenTanuki

/-- Over the field with three elements, the product has tensor rank at most 15. -/
theorem main : tensorRank (Tensor.diagSkewTimesDiagSkew (R := ZMod 3) 3) ≤ 15 :=
  MatrixAlgebras.R002701.rank_le (ZMod 3)

end MatrixAlgebras.R002707
