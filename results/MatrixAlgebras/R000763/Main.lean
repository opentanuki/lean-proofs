import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 14` matrix by a
`14 × 14` matrix with at most `301` products of linear forms. Waksman's commutative algorithm uses
`301`. -/

namespace MatrixAlgebras.R000763

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 14, 14⟩` is at most
`301`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 14 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 301 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 14 14 301 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R000763
