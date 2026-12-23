import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 23` matrix by a
`23 × 23` matrix with at most `1081` products of linear forms. Rosowski's commutative algorithm uses
`1081`. -/

namespace MatrixAlgebras.R002029

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 23, 23⟩` is at most
`1081`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 23 23 : Tensor _ _ _ F).bilinearPolynomial ≤ 1081 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 23 23 1081 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002029
