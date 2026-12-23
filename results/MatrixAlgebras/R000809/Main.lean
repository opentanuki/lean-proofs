import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 10 matrix is 35. -/

namespace MatrixAlgebras.R000809

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 10⟩` has rank
35. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 10 : Tensor _ _ _ F) = 35 :=
  (tensorRank_matMul_two_two 10).trans (by norm_num)

end MatrixAlgebras.R000809
