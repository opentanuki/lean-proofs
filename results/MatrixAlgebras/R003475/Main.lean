import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 3` matrix by a
`3 × 3` matrix with at most `21` products of linear forms. Rosowski's commutative algorithm uses
`21`. -/

namespace MatrixAlgebras.R003475

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 3, 3⟩` is at most
`21`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 3 3 : Tensor _ _ _ F).bilinearPolynomial ≤ 21 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 3 3 21 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003475
