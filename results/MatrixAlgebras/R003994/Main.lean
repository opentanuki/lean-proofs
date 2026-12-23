import OpenTanuki.Standard.Blaeser

/-! Over every field, the tensor rank of the product of two 8 × 8 matrices is at least 136. -/

namespace MatrixAlgebras.R003994

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨8, 8, 8⟩` has rank at least 136. -/
theorem main (F : Type*) [Field F] :
    136 ≤ tensorRank (Tensor.matMul 8 8 8 : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_square F 8
  norm_num at h
  omega

end MatrixAlgebras.R003994
