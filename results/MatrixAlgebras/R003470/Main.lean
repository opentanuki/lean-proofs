import OpenTanuki.Standard.BlaeserRectangular

/-! Over every field, the tensor rank of the product of two 3 × 3 matrices is at least 19, by the
rectangular form of Bläser's bound. -/

namespace MatrixAlgebras.R003470

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨3, 3, 3⟩` has rank at least 19. -/
theorem main (F : Type*) [Field F] :
    19 ≤ tensorRank (Tensor.matMul 3 3 3 : Tensor _ _ _ F) :=
  le_trans (by norm_num) (tensorRank_matMul_blaeser_rectangular F 3 3 (by norm_num) le_rfl)

end MatrixAlgebras.R003470
