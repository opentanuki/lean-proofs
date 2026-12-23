import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 13` matrix by a
`13 × 13` matrix with at most `351` products of linear forms. Rosowski's commutative algorithm uses
`351`. -/

namespace MatrixAlgebras.R001939

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 13, 13⟩` is at most
`351`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 13 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 351 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 13 13 351 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001939
