import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 21` matrix by a
`21 × 21` matrix with at most `672` products of linear forms. Rosowski's commutative algorithm uses
`672`. -/

namespace MatrixAlgebras.R001021

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 21, 21⟩` is at most
`672`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 21 21 : Tensor _ _ _ F).bilinearPolynomial ≤ 672 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 21 21 672 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001021
