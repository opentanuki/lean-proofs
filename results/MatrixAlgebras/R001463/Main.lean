import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 4` matrix by a
`4 × 5` matrix with at most `32` products of linear forms. Waksman's commutative algorithm uses
`32`. -/

namespace MatrixAlgebras.R001463

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 4, 5⟩` is at most
`32`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 4 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 32 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 4 5 32 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001463
