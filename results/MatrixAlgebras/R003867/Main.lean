import OpenTanuki.Standard.Blaeser

/-! Over every field, the tensor rank of the product of two 12 × 12 matrices is at least 324. -/

namespace MatrixAlgebras.R003867

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨12, 12, 12⟩` has rank at least 324. -/
theorem main (F : Type*) [Field F] :
    324 ≤ tensorRank (Tensor.matMul 12 12 12 : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_square F 12
  norm_num at h
  omega

end MatrixAlgebras.R003867
