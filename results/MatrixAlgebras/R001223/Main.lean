import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 25` matrix with at most `114` products of linear forms. Rosowski's commutative algorithm uses
`114`. -/

namespace MatrixAlgebras.R001223

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 25⟩` is at most
`114`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 25 : Tensor _ _ _ F).bilinearPolynomial ≤ 114 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 3 25 114 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001223
