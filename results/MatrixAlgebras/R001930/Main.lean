import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 12` matrix by a
`12 × 12` matrix with at most `300` products of linear forms. Waksman's commutative algorithm uses
`300`. -/

namespace MatrixAlgebras.R001930

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 12, 12⟩` is at most
`300`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 12 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 300 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 12 12 300 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001930
