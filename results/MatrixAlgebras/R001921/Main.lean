import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 11` matrix by a
`11 × 11` matrix with at most `253` products of linear forms. Rosowski's commutative algorithm uses
`253`. -/

namespace MatrixAlgebras.R001921

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 11, 11⟩` is at most
`253`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 11 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 253 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 11 11 253 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001921
