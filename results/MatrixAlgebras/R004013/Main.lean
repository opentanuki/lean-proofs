import OpenTanuki.Standard.Blaeser

/-! Over every field, the tensor rank of the product of two 9 × 9 matrices is at least 176. -/

namespace MatrixAlgebras.R004013

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨9, 9, 9⟩` has rank at least 176. -/
theorem main (F : Type*) [Field F] :
    176 ≤ tensorRank (Tensor.matMul 9 9 9 : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_square F 9
  norm_num at h
  omega

end MatrixAlgebras.R004013
