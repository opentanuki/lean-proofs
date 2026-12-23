import OpenTanuki.Standard.TwoByTwo
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the tensor rank of the product of a 2 × 2 matrix and a 2 × 8
matrix is 28. -/

namespace MatrixAlgebras.R000989

open OpenTanuki

/-- Over the field with three elements, the matrix multiplication tensor `⟨2, 2, 8⟩` has rank 28. -/
theorem main :
    tensorRank (Tensor.matMul 2 2 8 : Tensor _ _ _ (ZMod 3)) = 28 :=
  (tensorRank_matMul_two_two 8).trans (by norm_num)

end MatrixAlgebras.R000989
