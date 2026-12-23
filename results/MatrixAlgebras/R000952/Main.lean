import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 7 matrix is 25. -/

namespace MatrixAlgebras.R000952

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 7⟩` has rank
25. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 7 : Tensor _ _ _ F) = 25 :=
  (tensorRank_matMul_two_two 7).trans (by norm_num)

end MatrixAlgebras.R000952
