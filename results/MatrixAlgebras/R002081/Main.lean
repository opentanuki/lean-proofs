import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `3 × 3` matrix by a
`3 × 6` matrix with at most `40` products of linear forms. Rosowski's commutative algorithm uses
`40`. -/

namespace MatrixAlgebras.R002081

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨3, 3, 6⟩` is at most
`40`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 3 3 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 40 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 3 3 6 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002081
