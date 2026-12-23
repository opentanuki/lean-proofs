import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 10` matrix by a
`10 × 10` matrix with at most `210` products of linear forms. Waksman's commutative algorithm uses
`210`. -/

namespace MatrixAlgebras.R001912

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 10, 10⟩` is at most
`210`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 10 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 210 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 10 10 210 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001912
