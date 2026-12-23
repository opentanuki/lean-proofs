import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 23` matrix by a
`23 × 23` matrix with at most `805` products of linear forms. Rosowski's commutative algorithm uses
`805`. -/

namespace MatrixAlgebras.R001039

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 23, 23⟩` is at most
`805`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 23 23 : Tensor _ _ _ F).bilinearPolynomial ≤ 805 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 23 23 805 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R001039
