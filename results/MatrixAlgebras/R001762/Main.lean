import MatrixAlgebras.R001760.Main
import OpenTanuki.Border.Basic

/-! Over every field of characteristic `0`, the border rank of multiplying a `2 × 7` matrix by a `7 × 9` matrix is at most `98`. -/

namespace MatrixAlgebras.R001762

open OpenTanuki

/-- Over every field of characteristic `0`, the border rank of multiplying a `2 × 7` matrix by a `7 × 9` matrix is at most `98`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    borderRank (Tensor.matMul (R := F) 2 7 9) ≤ 98 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R001760.main F)

end MatrixAlgebras.R001762
