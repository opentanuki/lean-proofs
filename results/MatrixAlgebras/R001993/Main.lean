import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 19` matrix by a
`19 × 19` matrix with at most `741` products of linear forms. Rosowski's commutative algorithm uses
`741`. -/

namespace MatrixAlgebras.R001993

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 19, 19⟩` is at most
`741`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 19 19 : Tensor _ _ _ F).bilinearPolynomial ≤ 741 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 19 19 741 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001993
