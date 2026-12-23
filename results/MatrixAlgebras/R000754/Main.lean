import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a quadratic algorithm multiplies a `2 × 13` matrix by a
`13 × 13` matrix with at most `260` products of linear forms. Rosowski's commutative algorithm uses
`260`. -/

namespace MatrixAlgebras.R000754

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the quadratic complexity of `⟨2, 13, 13⟩` is at most
`260`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    quadraticComplexity (Tensor.matMul 2 13 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 260 :=
  quadraticComplexity_matMul_rosowski_odd_le F 2 13 13 260 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R000754
