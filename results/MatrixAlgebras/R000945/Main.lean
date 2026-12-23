import OpenTanuki.Standard.TwoByTwo
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the tensor rank of the product of a 2 × 2 matrix and a 2 × 6
matrix is 21. -/

namespace MatrixAlgebras.R000945

open OpenTanuki

/-- Over the field with three elements, the matrix multiplication tensor `⟨2, 2, 6⟩` has rank 21. -/
theorem main :
    tensorRank (Tensor.matMul 2 2 6 : Tensor _ _ _ (ZMod 3)) = 21 :=
  (tensorRank_matMul_two_two 6).trans (by norm_num)

end MatrixAlgebras.R000945
