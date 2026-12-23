import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `4 × 5` matrix by a
`5 × 5` matrix with at most `70` products of linear forms. Rosowski's commutative algorithm uses
`70`. -/

namespace MatrixAlgebras.R002351

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨4, 5, 5⟩` is at most
`70`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 4 5 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 70 :=
  quadraticComplexity_matMul_rosowski_odd_le F 4 5 5 70 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R002351
