import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 22` matrix by a
`22 × 22` matrix with at most `990` products of linear forms. Waksman's commutative algorithm uses
`990`. -/

namespace MatrixAlgebras.R002020

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 22, 22⟩` is at most
`990`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 22 22 : Tensor _ _ _ F).bilinearPolynomial ≤ 990 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 22 22 990 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002020
