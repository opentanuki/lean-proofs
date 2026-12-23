import OpenTanuki.Catalogue.MatMulSchoolbook

/-! Over every field, the product of a 2 × 2 matrix and a 2 × p matrix is computed by a
straight-line program with 6p operations, two products and one addition for each entry. -/

namespace MatrixAlgebras.R000161

open OpenTanuki

/-- Over every field, `⟨2, 2, p⟩` has total complexity at most `6p`. -/
theorem main (F : Type*) [Field F] (p : ℕ) :
    StraightLine.totalComplexity
      (Tensor.matMul 2 2 p : Tensor _ _ _ F).bilinearPolynomial ≤ 6 * p :=
  (Tensor.totalComplexity_matMul_le F 2 2 p).trans (le_of_eq (by rw [show 2 * 2 - 1 = 3 from rfl]; ring))

end MatrixAlgebras.R000161
