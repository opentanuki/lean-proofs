import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 5` matrix by a
`5 × 5` matrix with at most `40` products of linear forms. Rosowski's commutative algorithm uses
`40`. -/

namespace MatrixAlgebras.R001596

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 5, 5⟩` is at most
`40`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 5 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 40 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 5 5 40 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001596
