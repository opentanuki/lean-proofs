import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 20` matrix by a
`20 × 20` matrix with at most `610` products of linear forms. Waksman's commutative algorithm uses
`610`. -/

namespace MatrixAlgebras.R001012

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 20, 20⟩` is at most
`610`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 20 20 : Tensor _ _ _ F).bilinearPolynomial ≤ 610 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 20 20 610 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001012
