import OpenTanuki.Standard.Blaeser

/-! Over every field, the tensor rank of the product of two 16 × 16 matrices is at least 592. -/

namespace MatrixAlgebras.R003926

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨16, 16, 16⟩` has rank at least 592. -/
theorem main (F : Type*) [Field F] :
    592 ≤ tensorRank (Tensor.matMul 16 16 16 : Tensor _ _ _ F) := by
  have h := tensorRank_matMul_blaeser_square F 16
  norm_num at h
  omega

end MatrixAlgebras.R003926
