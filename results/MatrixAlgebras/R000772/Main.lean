import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 15` matrix by a
`15 × 15` matrix with at most `345` products of linear forms. Rosowski's commutative algorithm uses
`345`. -/

namespace MatrixAlgebras.R000772

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 15, 15⟩` is at most
`345`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 15 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 345 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 15 15 345 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R000772
