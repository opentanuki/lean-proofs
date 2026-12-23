import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 15 matrix is 53. -/

namespace MatrixAlgebras.R000849

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 15⟩` has rank
53. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 15 : Tensor _ _ _ F) = 53 :=
  (tensorRank_matMul_two_two 15).trans (by norm_num)

end MatrixAlgebras.R000849
