import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 15` matrix by a
`15 × 15` matrix with at most `465` products of linear forms. Rosowski's commutative algorithm uses
`465`. -/

namespace MatrixAlgebras.R001957

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 15, 15⟩` is at most
`465`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 15 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 465 :=
  quadraticComplexity_matMul_rosowski_odd_le F 3 15 15 465 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001957
