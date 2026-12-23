import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 7` matrix is at most `46`. -/

namespace MatrixAlgebras.R001505

open OpenTanuki

/-- Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 7` matrix is at most `46`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul (R := F) 2 4 7) ≤ 46 :=
  le_trans (tensorRank_matMul_two_four_le (R := F) 1 1) (by norm_num)

end MatrixAlgebras.R001505
