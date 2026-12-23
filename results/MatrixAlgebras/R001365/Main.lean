import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 9` matrix with at most `42` products of linear forms. Rosowski's commutative algorithm uses
`42`. -/

namespace MatrixAlgebras.R001365

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 9⟩` is at most
`42`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 42 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 3 9 42 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001365
