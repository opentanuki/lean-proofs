import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 4` matrix with at most `20` products of linear forms. Rosowski's commutative algorithm uses
`20`. -/

namespace MatrixAlgebras.R001261

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 4⟩` is at most
`20`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 4 : Tensor _ _ _ F).bilinearPolynomial ≤ 20 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 2 3 4 20 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001261
