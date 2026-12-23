import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 4 matrix is 14. -/

namespace MatrixAlgebras.R000886

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 4⟩` has rank
14. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 4 : Tensor _ _ _ F) = 14 :=
  (tensorRank_matMul_two_two 4).trans (by norm_num)

end MatrixAlgebras.R000886
