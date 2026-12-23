import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `4 × 4` matrix by a
`4 × 6` matrix with at most `66` products of linear forms. Waksman's commutative algorithm uses
`66`. -/

namespace MatrixAlgebras.R002326

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨4, 4, 6⟩` is at most
`66`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 4 4 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 66 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 4 4 6 66 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002326
