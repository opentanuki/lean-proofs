import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 9 matrix is 32. -/

namespace MatrixAlgebras.R000996

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 9⟩` has rank
32. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 9 : Tensor _ _ _ F) = 32 :=
  (tensorRank_matMul_two_two 9).trans (by norm_num)

end MatrixAlgebras.R000996
