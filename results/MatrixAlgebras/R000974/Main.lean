import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 8 matrix is 28. -/

namespace MatrixAlgebras.R000974

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 8⟩` has rank
28. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 8 : Tensor _ _ _ F) = 28 :=
  (tensorRank_matMul_two_two 8).trans (by norm_num)

end MatrixAlgebras.R000974
