import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 3` matrix by a
`3 × 4` matrix with at most `28` products of linear forms. Rosowski's commutative algorithm uses
`28`. -/

namespace MatrixAlgebras.R002047

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 3, 4⟩` is at most
`28`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 3 4 : Tensor _ _ _ F).bilinearPolynomial ≤ 28 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 3 3 4 28 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002047
