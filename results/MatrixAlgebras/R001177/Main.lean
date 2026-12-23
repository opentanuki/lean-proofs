import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 15` matrix with at most `69` products of linear forms. Rosowski's commutative algorithm uses
`69`. -/

namespace MatrixAlgebras.R001177

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 15⟩` is at most
`69`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 69 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 3 15 69 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001177
