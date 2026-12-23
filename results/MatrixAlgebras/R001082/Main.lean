import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 3` matrix by a
`3 × 11` matrix with at most `51` products of linear forms. Rosowski's commutative algorithm uses
`51`. -/

namespace MatrixAlgebras.R001082

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 3, 11⟩` is at most
`51`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 3 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 51 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 3 11 51 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001082
