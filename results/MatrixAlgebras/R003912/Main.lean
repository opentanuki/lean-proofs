import OpenTanuki.Standard.Blaeser

/-! Over every field, the tensor rank of the product of two 15 × 15 matrices is at least 518. -/

namespace MatrixAlgebras.R003912

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨15, 15, 15⟩` has rank at least 518. -/
theorem main (F : Type*) [Field F] :
    518 ≤ tensorRank (Tensor.matMul 15 15 15 : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_square F 15
  norm_num at h
  omega

end MatrixAlgebras.R003912
