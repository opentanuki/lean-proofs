import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 6` matrix with at most `29` products of linear forms. Rosowski's commutative algorithm uses
`29`. -/

namespace MatrixAlgebras.R001298

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 6⟩` is at most
`29`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 29 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 2 3 6 29 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001298
