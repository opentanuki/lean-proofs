import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 24` matrix by a
`24 × 24` matrix with at most `876` products of linear forms. Waksman's commutative algorithm uses
`876`. -/

namespace MatrixAlgebras.R001048

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 24, 24⟩` is at most
`876`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 24 24 : Tensor _ _ _ F).bilinearPolynomial ≤ 876 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 24 24 876 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001048
