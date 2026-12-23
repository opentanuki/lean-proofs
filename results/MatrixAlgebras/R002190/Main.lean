import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 4` matrix by a
`4 × 7` matrix with at most `60` products of linear forms. Waksman's commutative algorithm uses
`60`. -/

namespace MatrixAlgebras.R002190

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 4, 7⟩` is at most
`60`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 4 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 60 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 4 7 60 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002190
