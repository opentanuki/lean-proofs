import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 3 matrix is 11. -/

namespace MatrixAlgebras.R000865

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 3⟩` has rank
11. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 3 : Tensor _ _ _ F) = 11 :=
  (tensorRank_matMul_two_two 3).trans (by norm_num)

end MatrixAlgebras.R000865
