import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 16` matrix with at most `74` products of linear forms. Rosowski's commutative algorithm uses
`74`. -/

namespace MatrixAlgebras.R001200

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 16⟩` is at most
`74`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 74 :=
  quadraticComplexity_matMul_rosowski_odd_even_le F 2 3 16 74 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001200
