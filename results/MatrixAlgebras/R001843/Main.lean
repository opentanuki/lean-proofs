import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 9` matrix by a
`9 × 11` matrix with at most `153` products of linear forms. Rosowski's commutative algorithm uses
`153`. -/

namespace MatrixAlgebras.R001843

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 9, 11⟩` is at most
`153`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 9 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 153 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 9 11 153 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001843
