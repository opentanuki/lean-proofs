import OpenTanuki.Standard.BlaeserRectangular
import OpenTanuki.Catalogue.MatMulCycle

/-! Over every field of characteristic zero, the tensor rank of the product of a 3 × 3 matrix and a
3 × 4 matrix is at least 24, by Bläser's bound for `⟨3, 4, 3⟩` and the cyclic symmetry of matrix
multiplication. -/

namespace MatrixAlgebras.R002039

open OpenTanuki

/-- Over every field of characteristic zero, the matrix multiplication tensor `⟨3, 3, 4⟩` has rank
at least 24. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    24 ≤ tensorRank (Tensor.matMul 3 3 4 : Tensor _ _ _ F) := by
  rw [Tensor.tensorRank_matMul_cycle 4 3 3, Tensor.tensorRank_matMul_cycle 3 4 3]
  exact le_trans (by norm_num) (tensorRank_matMul_blaeser_rectangular F 3 4 le_rfl (by norm_num))

end MatrixAlgebras.R002039
