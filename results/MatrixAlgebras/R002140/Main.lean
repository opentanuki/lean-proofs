import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 4` matrix by a
`4 × 5` matrix with at most `44` products of linear forms. Waksman's commutative algorithm uses
`44`. -/

namespace MatrixAlgebras.R002140

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 4, 5⟩` is at most
`44`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 4 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 44 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 4 5 44 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002140
