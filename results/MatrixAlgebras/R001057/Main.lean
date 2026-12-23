import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 10` matrix with at most `47` products of linear forms. Rosowski's commutative algorithm uses
`47`. -/

namespace MatrixAlgebras.R001057

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 10⟩` is at most
`47`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 47 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 2 3 10 47 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001057
