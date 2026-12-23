import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `5 × 6` matrix by a
`6 × 6` matrix with at most `120` products of linear forms. Waksman's commutative algorithm uses
`120`. -/

namespace MatrixAlgebras.R002440

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨5, 6, 6⟩` is at most
`120`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 5 6 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 120 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 5 6 6 120 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002440
