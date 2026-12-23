import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 19` matrix by a
`19 × 19` matrix with at most `551` products of linear forms. Rosowski's commutative algorithm uses
`551`. -/

namespace MatrixAlgebras.R000808

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 19, 19⟩` is at most
`551`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 19 19 : Tensor _ _ _ F).bilinearPolynomial ≤ 551 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 19 19 551 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R000808
