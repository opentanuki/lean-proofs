import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 21` matrix by a
`21 × 21` matrix with at most `903` products of linear forms. Rosowski's commutative algorithm uses
`903`. -/

namespace MatrixAlgebras.R002011

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 21, 21⟩` is at most
`903`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 21 21 : Tensor _ _ _ F).bilinearPolynomial ≤ 903 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 21 21 903 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002011
