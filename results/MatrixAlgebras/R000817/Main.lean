import OpenTanuki.Standard.TwoByTwo

/-! Over every field of characteristic zero, the tensor rank of the product of a 2 × 2 matrix and a
2 × 11 matrix is 39. -/

namespace MatrixAlgebras.R000817

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨2, 2, 11⟩` has rank
39. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    tensorRank (Tensor.matMul 2 2 11 : Tensor _ _ _ F) = 39 :=
  (tensorRank_matMul_two_two 11).trans (by norm_num)

end MatrixAlgebras.R000817
