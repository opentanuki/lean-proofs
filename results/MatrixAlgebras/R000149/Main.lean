import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field, a quadratic algorithm for the product of an m × 2 matrix and a 2 × p matrix
uses at least mp products of linear forms, one for each of its linearly independent outputs. -/

namespace MatrixAlgebras.R000149

open OpenTanuki

/-- Over every field, every program for `⟨m, 2, p⟩` uses at least `mp` products. -/
theorem main (F : Type*) [Field F] (m p : ℕ) :
    m * p ≤ StraightLine.multiplicativeComplexity
      (Tensor.matMul m 2 p : Tensor _ _ _ F).bilinearPolynomial :=
  Tensor.le_multiplicativeComplexity_matMul F m 2 p (by norm_num)

end MatrixAlgebras.R000149
