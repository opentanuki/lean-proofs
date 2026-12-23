import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 5` matrix by a
`5 × 6` matrix with at most `66` products of linear forms. Rosowski's commutative algorithm uses
`66`. -/

namespace MatrixAlgebras.R002240

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 5, 6⟩` is at most
`66`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 5 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 66 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 3 5 6 66 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002240
