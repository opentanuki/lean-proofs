import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 12` matrix is at most `60`. -/

namespace MatrixAlgebras.R001100

open OpenTanuki

/-- Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 12` matrix is at most `60`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul (R := F) 2 3 12) ≤ 60 :=
  le_trans (tensorRank_matMul_two_three_le (R := F) 12 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001100
