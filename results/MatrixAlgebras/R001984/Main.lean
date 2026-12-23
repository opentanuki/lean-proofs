import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 18` matrix by a
`18 × 18` matrix with at most `666` products of linear forms. Waksman's commutative algorithm uses
`666`. -/

namespace MatrixAlgebras.R001984

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 18, 18⟩` is at most
`666`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 18 18 : Tensor _ _ _ F).bilinearPolynomial ≤ 666 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 18 18 666 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001984
