import OpenTanuki.Standard.TwoByTwo
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the tensor rank of the product of a 2 × 2 matrix and a 2 × 7
matrix is 25. -/

namespace MatrixAlgebras.R000967

open OpenTanuki

/-- Over the field with three elements, the matrix multiplication tensor `⟨2, 2, 7⟩` has rank 25. -/
theorem main :
    tensorRank (Tensor.matMul 2 2 7 : Tensor _ _ _ (ZMod 3)) = 25 :=
  (tensorRank_matMul_two_two 7).trans (by norm_num)

end MatrixAlgebras.R000967
