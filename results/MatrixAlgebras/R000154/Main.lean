import OpenTanuki.Catalogue.MatMulSchoolbook

/-! Over every field, the product of an m × 2 matrix and a 2 × p matrix is computed by a
straight-line program with 3mp operations, two products and one addition for each entry. -/

namespace MatrixAlgebras.R000154

open OpenTanuki

/-- Over every field, `⟨m, 2, p⟩` has total complexity at most `3mp`. -/
theorem main (F : Type*) [Field F] (m p : ℕ) :
    StraightLine.totalComplexity
      (Tensor.matMul m 2 p : Tensor _ _ _ F).bilinearPolynomial ≤ 3 * m * p :=
  (Tensor.totalComplexity_matMul_le F m 2 p).trans (le_of_eq (by rw [show 2 * 2 - 1 = 3 from rfl]; ring))

end MatrixAlgebras.R000154
