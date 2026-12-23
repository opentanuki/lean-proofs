import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 2` matrix by a
`2 × 10` matrix with at most `31` products of linear forms. Waksman's commutative algorithm uses
`31`. -/

namespace MatrixAlgebras.R000816

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 2, 10⟩` is at most
`31`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 2 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 31 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 2 10 31 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R000816
