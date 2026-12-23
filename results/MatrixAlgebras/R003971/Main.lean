import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `6 × 6` matrix by a
`6 × 6` matrix with at most `141` products of linear forms. Waksman's commutative algorithm uses
`141`. -/

namespace MatrixAlgebras.R003971

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨6, 6, 6⟩` is at most
`141`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 6 6 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 141 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 6 6 6 141 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003971
