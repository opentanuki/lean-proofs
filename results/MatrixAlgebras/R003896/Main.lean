import OpenTanuki.Standard.Blaeser

/-! Over every field, the tensor rank of the product of two 14 × 14 matrices is at least 448. -/

namespace MatrixAlgebras.R003896

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨14, 14, 14⟩` has rank at least 448. -/
theorem main (F : Type*) [Field F] :
    448 ≤ tensorRank (Tensor.matMul 14 14 14 : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_square F 14
  norm_num at h
  omega

end MatrixAlgebras.R003896
