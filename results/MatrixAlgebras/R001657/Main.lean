import OpenTanuki.Catalogue.FlipGraphSchemes

/-! Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 6` matrix by a `6 × 6` matrix is at most `57`. -/

namespace MatrixAlgebras.R001657

open OpenTanuki

/-- Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 6` matrix by a `6 × 6` matrix is at most `57`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul (R := F) 2 6 6) ≤ 57 :=
  le_trans (tensorRank_matMul_twoSixSix_le (R := F)) (by norm_num)

end MatrixAlgebras.R001657
