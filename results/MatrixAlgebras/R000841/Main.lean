import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 14 matrix is 49. -/

namespace MatrixAlgebras.R000841

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 14⟩` has rank
49. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 14 : Tensor _ _ _ F) = 49 :=
  (tensorRank_matMul_two_two 14).trans (by norm_num)

end MatrixAlgebras.R000841
