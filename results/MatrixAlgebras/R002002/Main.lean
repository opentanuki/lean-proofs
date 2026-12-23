import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 20` matrix by a
`20 × 20` matrix with at most `820` products of linear forms. Waksman's commutative algorithm uses
`820`. -/

namespace MatrixAlgebras.R002002

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 20, 20⟩` is at most
`820`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 20 20 : Tensor _ _ _ F).bilinearPolynomial ≤ 820 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 20 20 820 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002002
