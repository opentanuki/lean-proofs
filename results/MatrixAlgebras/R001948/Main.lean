import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 14` matrix by a
`14 × 14` matrix with at most `406` products of linear forms. Waksman's commutative algorithm uses
`406`. -/

namespace MatrixAlgebras.R001948

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 14, 14⟩` is at most
`406`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 14 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 406 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 14 14 406 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001948
