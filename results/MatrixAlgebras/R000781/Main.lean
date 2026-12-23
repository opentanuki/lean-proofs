import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 16` matrix by a
`16 × 16` matrix with at most `392` products of linear forms. Waksman's commutative algorithm uses
`392`. -/

namespace MatrixAlgebras.R000781

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 16, 16⟩` is at most
`392`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 16 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 392 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact quadraticComplexity_matMul_waksman_le F 2 16 16 392 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R000781
