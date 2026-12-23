import OpenTanuki.Catalogue.HopcroftKerrSchemes
import OpenTanuki.Catalogue.TwoThreeSchemes

/-! Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 99` matrix is at most `488`. -/

namespace MatrixAlgebras.R001383

open OpenTanuki

/-- Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 99` matrix is at most `488`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul (R := F) 2 3 99) ≤ 488 :=
  le_trans (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_add_right_le_of_le (tensorRank_matMul_two_three_13_le_of_charZero F)
      (tensorRank_matMul_two_three_25_le_of_charZero F))
      (tensorRank_matMul_two_three_25_le_of_charZero F))
      (tensorRank_matMul_two_three_25_le_of_charZero F))
      (tensorRank_matMul_two_three_le (R := F) 11 (by norm_num)))
    (by norm_num)

end MatrixAlgebras.R001383
