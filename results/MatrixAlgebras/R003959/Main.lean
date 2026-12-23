import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a quadratic algorithm multiplies a `5 × 5` matrix by a `5 × 5` matrix with at
most `85` products of linear forms. Rosowski's commutative algorithm uses `85`. -/

namespace MatrixAlgebras.R003959

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨5, 5, 5⟩` is at most `85`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 5 5 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 85 :=
  quadraticComplexity_matMul_rosowski_odd_le F 5 5 5 85 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003959
