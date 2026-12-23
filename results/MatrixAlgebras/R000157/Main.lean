import OpenTanuki.Standard.TwoByTwo
import OpenTanuki.Complexity.BilinearRank

/-! Over every field, the product of a 2 × 2 matrix and a 2 × p matrix has a quadratic algorithm
with ⌈7p/2⌉ products, read off a bilinear algorithm of that length. -/

namespace MatrixAlgebras.R000157

open OpenTanuki

/-- Over every field, some program for `⟨2, 2, p⟩` uses at most `⌈7p/2⌉` products, written as `(7p +
1) / 2` with division of natural numbers. -/
theorem main (F : Type*) [Field F] (p : ℕ) :
    StraightLine.multiplicativeComplexity
      (Tensor.matMul 2 2 p : Tensor _ _ _ F).bilinearPolynomial ≤ (7 * p + 1) / 2 :=
  (StraightLine.multiplicativeComplexity_bilinearPolynomial_le _).trans
    (tensorRank_matMul_two_two p).le

end MatrixAlgebras.R000157
