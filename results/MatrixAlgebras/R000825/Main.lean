import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 12 matrix is 42. -/

namespace MatrixAlgebras.R000825

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 12⟩` has rank
42. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 12 : Tensor _ _ _ F) = 42 :=
  (tensorRank_matMul_two_two 12).trans (by norm_num)

end MatrixAlgebras.R000825
