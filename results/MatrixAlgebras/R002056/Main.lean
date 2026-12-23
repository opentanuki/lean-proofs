import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 3` matrix by a
`3 × 5` matrix with at most `33` products of linear forms. Rosowski's commutative algorithm uses
`33`. -/

namespace MatrixAlgebras.R002056

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 3, 5⟩` is at most
`33`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 3 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 33 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 3 5 33 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002056
