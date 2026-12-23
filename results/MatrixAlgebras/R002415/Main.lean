import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `5 × 5` matrix by a
`5 × 6` matrix with at most `102` products of linear forms. Rosowski's commutative algorithm uses
`102`. -/

namespace MatrixAlgebras.R002415

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨5, 5, 6⟩` is at most
`102`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 5 5 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 102 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 5 5 6 102 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002415
