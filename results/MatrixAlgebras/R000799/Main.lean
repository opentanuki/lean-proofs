import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 18` matrix by a
`18 × 18` matrix with at most `495` products of linear forms. Waksman's commutative algorithm uses
`495`. -/

namespace MatrixAlgebras.R000799

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 18, 18⟩` is at most
`495`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 18 18 : Tensor _ _ _ F).bilinearPolynomial ≤ 495 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 18 18 495 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R000799
