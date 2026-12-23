import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 5` matrix by a
`5 × 6` matrix with at most `48` products of linear forms. Rosowski's commutative algorithm uses
`48`. -/

namespace MatrixAlgebras.R001605

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 5, 6⟩` is at most
`48`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 5 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 48 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 2 5 6 48 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001605
