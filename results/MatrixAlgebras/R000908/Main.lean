import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 5 matrix is 18. -/

namespace MatrixAlgebras.R000908

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 5⟩` has rank
18. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 5 : Tensor _ _ _ F) = 18 :=
  (tensorRank_matMul_two_two 5).trans (by norm_num)

end MatrixAlgebras.R000908
