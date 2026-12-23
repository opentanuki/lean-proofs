import OpenTanuki.Standard.TwoByTwo
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the tensor rank of the product of a 2 × 2 matrix and a 2 × 3
matrix is 11. -/

namespace MatrixAlgebras.R000879

open OpenTanuki

/-- Over the field with three elements, the matrix multiplication tensor `⟨2, 2, 3⟩` has rank 11. -/
theorem main :
    tensorRank (Tensor.matMul 2 2 3 : Tensor _ _ _ (ZMod 3)) = 11 :=
  (tensorRank_matMul_two_two 3).trans (by norm_num)

end MatrixAlgebras.R000879
