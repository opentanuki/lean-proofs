import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 11` matrix is at most `55`. -/

namespace MatrixAlgebras.R001075

open OpenTanuki

/-- Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 3` matrix by a `3 × 11` matrix is at most `55`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul (R := F) 2 3 11) ≤ 55 :=
  le_trans (tensorRank_matMul_two_three_le (R := F) 11 (by norm_num)) (by norm_num)

end MatrixAlgebras.R001075
