import OpenTanuki.Catalogue.HopcroftKerrSchemes
import OpenTanuki.Catalogue.TwoThreeSchemes

/-! Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 25` matrix is at most `123`. -/

namespace MatrixAlgebras.R001216

open OpenTanuki

/-- Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 25` matrix is at most `123`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul (R := F) 2 3 25) ≤ 123 :=
  (tensorRank_matMul_two_three_25_le_of_charZero F)

end MatrixAlgebras.R001216
