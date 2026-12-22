import OpenTanuki.Standard.BorderRankTwo

/-! The multiplication of two `2 × 2` matrices has border rank exactly seven over every field. -/

namespace MatrixAlgebras.BorderRankTwo

open OpenTanuki

/-- Over every field, the border rank of `2 × 2` matrix multiplication is seven. -/
theorem main (F : Type*) [Field F] : borderRank (Tensor.matMul (R := F) 2 2 2) = 7 :=
  borderRank_matMul_two F

end MatrixAlgebras.BorderRankTwo
