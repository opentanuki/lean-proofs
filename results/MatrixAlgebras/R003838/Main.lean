import OpenTanuki.Standard.Blaeser

/-! Over every field, the tensor rank of the product of two 10 × 10 matrices is at least 220. -/

namespace MatrixAlgebras.R003838

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨10, 10, 10⟩` has rank at least 220. -/
theorem main (F : Type*) [Field F] :
    220 ≤ tensorRank (Tensor.matMul 10 10 10 : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_square F 10
  norm_num at h
  omega

end MatrixAlgebras.R003838
