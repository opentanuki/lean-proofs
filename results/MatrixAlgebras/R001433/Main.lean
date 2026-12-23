import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 4` matrix by a
`4 × 12` matrix with at most `74` products of linear forms. Waksman's commutative algorithm uses
`74`. -/

namespace MatrixAlgebras.R001433

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 4, 12⟩` is at most
`74`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 4 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 74 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 4 12 74 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001433
