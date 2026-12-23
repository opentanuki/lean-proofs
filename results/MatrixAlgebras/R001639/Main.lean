import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 6` matrix by a
`6 × 12` matrix with at most `111` products of linear forms. Waksman's commutative algorithm uses
`111`. -/

namespace MatrixAlgebras.R001639

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 6, 12⟩` is at most
`111`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 6 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 111 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 6 12 111 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001639
