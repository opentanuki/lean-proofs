import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field, a straight-line program for the product of a 2 × 2 matrix and a 2 × p matrix
uses at least 2p operations, one for each of its linearly independent outputs. -/

namespace MatrixAlgebras.R000160

open OpenTanuki

/-- Over every field, every program for `⟨2, 2, p⟩` uses at least `2p` operations. -/
theorem main (F : Type*) [Field F] (p : ℕ) :
    2 * p ≤ StraightLine.totalComplexity
      (Tensor.matMul 2 2 p : Tensor _ _ _ F).bilinearPolynomial :=
  Tensor.le_totalComplexity_matMul F 2 2 p (by norm_num)

end MatrixAlgebras.R000160
