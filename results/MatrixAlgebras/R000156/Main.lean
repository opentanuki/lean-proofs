import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field, a quadratic algorithm for the product of a 2 × 2 matrix and a 2 × p matrix
uses at least 2p products of linear forms, one for each of its linearly independent outputs. -/

namespace MatrixAlgebras.R000156

open OpenTanuki

/-- Over every field, every program for `⟨2, 2, p⟩` uses at least `2p` products. -/
theorem main (F : Type*) [Field F] (p : ℕ) :
    2 * p ≤ StraightLine.multiplicativeComplexity
      (Tensor.matMul 2 2 p : Tensor _ _ _ F).bilinearPolynomial :=
  Tensor.le_multiplicativeComplexity_matMul F 2 2 p (by norm_num)

end MatrixAlgebras.R000156
