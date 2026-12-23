import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 16 matrix is 56. -/

namespace MatrixAlgebras.R000857

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 16⟩` has rank
56. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 16 : Tensor _ _ _ F) = 56 :=
  (tensorRank_matMul_two_two 16).trans (by norm_num)

end MatrixAlgebras.R000857
