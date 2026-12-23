import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `4 × 4` matrix by a
`4 × 5` matrix with at most `56` products of linear forms. Waksman's commutative algorithm uses
`56`. -/

namespace MatrixAlgebras.R002301

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨4, 4, 5⟩` is at most
`56`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 4 4 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 56 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 4 4 5 56 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002301
