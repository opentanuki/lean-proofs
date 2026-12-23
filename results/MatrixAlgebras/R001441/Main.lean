import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 4` matrix by a
`4 × 4` matrix with at most `26` products of linear forms. Waksman's commutative algorithm uses
`26`. -/

namespace MatrixAlgebras.R001441

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 4, 4⟩` is at most
`26`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 4 4 : Tensor _ _ _ F).bilinearPolynomial ≤ 26 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 4 4 26 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001441
