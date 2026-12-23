import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 2` matrix by a
`2 × 5` matrix with at most `16` products of linear forms. Waksman's commutative algorithm uses
`16`. -/

namespace MatrixAlgebras.R000915

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 2, 5⟩` is at most
`16`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 2 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 16 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 2 5 16 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R000915
