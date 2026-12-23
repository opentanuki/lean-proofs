import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `8 × 8` matrix by a
`8 × 8` matrix with at most `316` products of linear forms. Waksman's commutative algorithm uses
`316`. -/

namespace MatrixAlgebras.R004003

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨8, 8, 8⟩` is at most
`316`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 8 8 8 : Tensor _ _ _ F).bilinearPolynomial ≤ 316 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 8 8 8 316 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R004003
