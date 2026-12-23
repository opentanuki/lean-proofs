import OpenTanuki.Standard.TwoByTwo
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the tensor rank of the product of a 2 × 2 matrix and a 2 × 4
matrix is 14. -/

namespace MatrixAlgebras.R000894

open OpenTanuki

/-- Over the field with two elements, the matrix multiplication tensor `⟨2, 2, 4⟩` has rank 14. -/
theorem main :
    tensorRank (Tensor.matMul 2 2 4 : Tensor _ _ _ (ZMod 2)) = 14 :=
  (tensorRank_matMul_two_two 4).trans (by norm_num)

end MatrixAlgebras.R000894
