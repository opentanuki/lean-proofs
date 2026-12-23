import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 8` matrix by a
`8 × 8` matrix with at most `136` products of linear forms. Waksman's commutative algorithm uses
`136`. -/

namespace MatrixAlgebras.R002283

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 8, 8⟩` is at most
`136`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 8 8 : Tensor _ _ _ F).bilinearPolynomial ≤ 136 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 8 8 136 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002283
