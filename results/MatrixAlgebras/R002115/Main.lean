import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 4` matrix by a
`4 × 4` matrix with at most `36` products of linear forms. Waksman's commutative algorithm uses
`36`. -/

namespace MatrixAlgebras.R002115

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 4, 4⟩` is at most
`36`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 4 4 : Tensor _ _ _ F).bilinearPolynomial ≤ 36 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 4 4 36 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002115
