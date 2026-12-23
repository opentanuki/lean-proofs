import MatrixAlgebras.R001896.Main
import OpenTanuki.Border.Basic

/-! Over every field of characteristic `0`, the border rank of multiplying a `2 × 9` matrix by a `9 × 9` matrix is at most `125`. -/

namespace MatrixAlgebras.R001898

open OpenTanuki

/-- Over every field of characteristic `0`, the border rank of multiplying a `2 × 9` matrix by a `9 × 9` matrix is at most `125`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    borderRank (Tensor.matMul (R := F) 2 9 9) ≤ 125 :=
  (borderRank_le_tensorRank _).trans (MatrixAlgebras.R001896.main F)

end MatrixAlgebras.R001898
