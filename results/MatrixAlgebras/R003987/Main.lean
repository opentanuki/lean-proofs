import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a quadratic algorithm multiplies a `7 × 7` matrix by a `7 × 7` matrix with at
most `217` products of linear forms. Rosowski's commutative algorithm uses `217`. -/

namespace MatrixAlgebras.R003987

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨7, 7, 7⟩` is at most `217`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 7 7 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 217 :=
  quadraticComplexity_matMul_rosowski_odd_le F 7 7 7 217 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003987
