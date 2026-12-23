import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 13 matrix is 46. -/

namespace MatrixAlgebras.R000833

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 13⟩` has rank
46. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 13 : Tensor _ _ _ F) = 46 :=
  (tensorRank_matMul_two_two 13).trans (by norm_num)

end MatrixAlgebras.R000833
