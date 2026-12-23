import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 17` matrix by a
`17 × 17` matrix with at most `595` products of linear forms. Rosowski's commutative algorithm uses
`595`. -/

namespace MatrixAlgebras.R001975

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 17, 17⟩` is at most
`595`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 17 17 : Tensor _ _ _ F).bilinearPolynomial ≤ 595 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 17 17 595 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001975
