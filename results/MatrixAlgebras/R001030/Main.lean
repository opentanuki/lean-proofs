import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 22` matrix by a
`22 × 22` matrix with at most `737` products of linear forms. Waksman's commutative algorithm uses
`737`. -/

namespace MatrixAlgebras.R001030

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 22, 22⟩` is at most
`737`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 22 22 : Tensor _ _ _ F).bilinearPolynomial ≤ 737 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 22 22 737 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001030
