import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 7` matrix by a
`7 × 7` matrix with at most `105` products of linear forms. Rosowski's commutative algorithm uses
`105`. -/

namespace MatrixAlgebras.R002274

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 7, 7⟩` is at most
`105`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 7 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 105 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 7 7 105 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002274
