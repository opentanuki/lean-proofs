import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 14` matrix with at most `65` products of linear forms. Rosowski's commutative algorithm uses
`65`. -/

namespace MatrixAlgebras.R001154

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 14⟩` is at most
`65`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 65 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 2 3 14 65 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001154
