import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 16` matrix by a
`16 × 16` matrix with at most `528` products of linear forms. Waksman's commutative algorithm uses
`528`. -/

namespace MatrixAlgebras.R001966

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 16, 16⟩` is at most
`528`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 16 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 528 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 16 16 528 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001966
