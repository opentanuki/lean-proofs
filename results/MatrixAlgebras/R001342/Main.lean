import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 8` matrix with at most `38` products of linear forms. Rosowski's commutative algorithm uses
`38`. -/

namespace MatrixAlgebras.R001342

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 8⟩` is at most
`38`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 8 : Tensor _ _ _ F).bilinearPolynomial ≤ 38 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 2 3 8 38 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001342
