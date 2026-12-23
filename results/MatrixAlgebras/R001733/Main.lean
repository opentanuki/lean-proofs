import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 7` matrix by a
`7 × 7` matrix with at most `77` products of linear forms. Rosowski's commutative algorithm uses
`77`. -/

namespace MatrixAlgebras.R001733

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 7, 7⟩` is at most
`77`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 7 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 77 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 7 7 77 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001733
