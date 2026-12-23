import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 24` matrix by a
`24 × 24` matrix with at most `1176` products of linear forms. Waksman's commutative algorithm uses
`1176`. -/

namespace MatrixAlgebras.R002038

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 24, 24⟩` is at most
`1176`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 24 24 : Tensor _ _ _ F).bilinearPolynomial ≤ 1176 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 3 24 24 1176 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R002038
