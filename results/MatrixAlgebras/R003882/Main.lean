import OpenTanuki.Standard.Blaeser

/-! Over every field, the tensor rank of the product of two 13 × 13 matrices is at least 384. -/

namespace MatrixAlgebras.R003882

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨13, 13, 13⟩` has rank at least 384. -/
theorem main (F : Type*) [Field F] :
    384 ≤ tensorRank (Tensor.matMul 13 13 13 : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_square F 13
  norm_num at h
  omega

end MatrixAlgebras.R003882
