import OpenTanuki.Catalogue.FlipGraphSchemes

/-! Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 5` matrix by a `5 × 5` matrix is at most `40`. -/

namespace MatrixAlgebras.R001589

open OpenTanuki

/-- Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 5` matrix by a `5 × 5` matrix is at most `40`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul (R := F) 2 5 5) ≤ 40 :=
  le_trans (tensorRank_matMul_twoFiveFive_le (R := F)) (by norm_num)

end MatrixAlgebras.R001589
