import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 17` matrix by a
`17 × 17` matrix with at most `442` products of linear forms. Rosowski's commutative algorithm uses
`442`. -/

namespace MatrixAlgebras.R000790

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 17, 17⟩` is at most
`442`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 17 17 : Tensor _ _ _ F).bilinearPolynomial ≤ 442 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 17 17 442 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R000790
