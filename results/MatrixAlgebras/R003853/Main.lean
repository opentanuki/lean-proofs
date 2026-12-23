import OpenTanuki.Standard.Blaeser

/-! Over every field, the tensor rank of the product of two 11 × 11 matrices is at least 270. -/

namespace MatrixAlgebras.R003853

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨11, 11, 11⟩` has rank at least 270. -/
theorem main (F : Type*) [Field F] :
    270 ≤ tensorRank (Tensor.matMul 11 11 11 : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_square F 11
  norm_num at h
  omega

end MatrixAlgebras.R003853
