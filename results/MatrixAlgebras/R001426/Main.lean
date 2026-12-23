import OpenTanuki.Catalogue.HopcroftKerrSchemes

/-! Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 12` matrix is at most `78`. -/

namespace MatrixAlgebras.R001426

open OpenTanuki

/-- Over every field of characteristic `0`, the tensor rank of multiplying a `2 × 4` matrix by a `4 × 12` matrix is at most `78`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul (R := F) 2 4 12) ≤ 78 :=
  le_trans (tensorRank_matMul_two_four_le (R := F) 3 0) (by norm_num)

end MatrixAlgebras.R001426
