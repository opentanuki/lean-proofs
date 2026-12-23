import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 12` matrix with at most `56` products of linear forms. Rosowski's commutative algorithm uses
`56`. -/

namespace MatrixAlgebras.R001107

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 12⟩` is at most
`56`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 56 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 2 3 12 56 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001107
