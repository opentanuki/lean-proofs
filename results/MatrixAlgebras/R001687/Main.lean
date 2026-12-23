import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 7` matrix by a
`7 × 11` matrix with at most `119` products of linear forms. Rosowski's commutative algorithm uses
`119`. -/

namespace MatrixAlgebras.R001687

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 7, 11⟩` is at most
`119`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 7 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 119 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 7 11 119 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001687
