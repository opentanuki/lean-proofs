import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 5` matrix by a
`5 × 11` matrix with at most `85` products of linear forms. Rosowski's commutative algorithm uses
`85`. -/

namespace MatrixAlgebras.R001571

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 5, 11⟩` is at most
`85`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 5 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 85 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 5 11 85 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001571
