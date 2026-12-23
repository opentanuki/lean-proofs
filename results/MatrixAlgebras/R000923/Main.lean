import OpenTanuki.Standard.TwoByTwo
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the tensor rank of the product of a 2 × 2 matrix and a 2 × 5
matrix is 18. -/

namespace MatrixAlgebras.R000923

open OpenTanuki

/-- Over the field with three elements, the matrix multiplication tensor `⟨2, 2, 5⟩` has rank 18. -/
theorem main :
    tensorRank (Tensor.matMul 2 2 5 : Tensor _ _ _ (ZMod 3)) = 18 :=
  (tensorRank_matMul_two_two 5).trans (by norm_num)

end MatrixAlgebras.R000923
