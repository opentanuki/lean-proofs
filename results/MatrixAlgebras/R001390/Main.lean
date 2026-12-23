import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 99` matrix with at most `447` products of linear forms. Rosowski's commutative algorithm uses
`447`. -/

namespace MatrixAlgebras.R001390

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 99⟩` is at most
`447`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 99 : Tensor _ _ _ F).bilinearPolynomial ≤ 447 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 3 99 447 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001390
