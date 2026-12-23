import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 5` matrix by a
`5 × 9` matrix with at most `70` products of linear forms. Rosowski's commutative algorithm uses
`70`. -/

namespace MatrixAlgebras.R001614

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 5, 9⟩` is at most
`70`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 5 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 70 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 5 9 70 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001614
