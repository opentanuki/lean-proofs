import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 3` matrix by a
`3 × 7` matrix with at most `45` products of linear forms. Rosowski's commutative algorithm uses
`45`. -/

namespace MatrixAlgebras.R002106

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 3, 7⟩` is at most
`45`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 3 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 45 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 3 7 45 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002106
