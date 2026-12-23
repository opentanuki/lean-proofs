import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 2` matrix by a
`2 × 9` matrix with at most `28` products of linear forms. Waksman's commutative algorithm uses
`28`. -/

namespace MatrixAlgebras.R001003

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 2, 9⟩` is at most
`28`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 2 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 28 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 2 9 28 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001003
