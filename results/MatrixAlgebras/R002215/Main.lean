import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 5` matrix by a
`5 × 5` matrix with at most `55` products of linear forms. Rosowski's commutative algorithm uses
`55`. -/

namespace MatrixAlgebras.R002215

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 5, 5⟩` is at most
`55`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 5 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 55 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 5 5 55 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002215
