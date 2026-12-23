import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 4` matrix by a
`4 × 11` matrix with at most `68` products of linear forms. Waksman's commutative algorithm uses
`68`. -/

namespace MatrixAlgebras.R001424

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 4, 11⟩` is at most
`68`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 4 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 68 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 4 11 68 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R001424
