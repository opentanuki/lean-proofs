import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 7` matrix by a
`7 × 9` matrix with at most `98` products of linear forms. Rosowski's commutative algorithm uses
`98`. -/

namespace MatrixAlgebras.R001767

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 7, 9⟩` is at most
`98`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 7 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 98 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 7 9 98 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001767
