import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 5` matrix with at most `24` products of linear forms. Rosowski's commutative algorithm uses
`24`. -/

namespace MatrixAlgebras.R001276

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 5⟩` is at most
`24`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 24 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 3 5 24 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001276
