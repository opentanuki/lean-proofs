import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 7` matrix with at most `33` products of linear forms. Rosowski's commutative algorithm uses
`33`. -/

namespace MatrixAlgebras.R001320

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 7⟩` is at most
`33`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 33 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 3 7 33 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001320
