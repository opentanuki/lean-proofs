import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field, a straight-line program for the product of an m × 2 matrix and a 2 × p matrix
uses at least mp operations, one for each of its linearly independent outputs. -/

namespace MatrixAlgebras.R000153

open OpenTanuki

/-- Over every field, every program for `⟨m, 2, p⟩` uses at least `mp` operations. -/
theorem main (F : Type*) [Field F] (m p : ℕ) :
    m * p ≤ StraightLine.totalComplexity
      (Tensor.matMul m 2 p : Tensor _ _ _ F).bilinearPolynomial :=
  Tensor.le_totalComplexity_matMul F m 2 p (by norm_num)

end MatrixAlgebras.R000153
