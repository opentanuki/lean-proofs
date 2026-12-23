import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a quadratic algorithm multiplies a `13 × 13` matrix by a `13 × 13` matrix with
at most `1261` products of linear forms. Rosowski's commutative algorithm uses `1261`. -/

namespace MatrixAlgebras.R003891

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨13, 13, 13⟩` is at most `1261`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 13 13 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 1261 :=
  quadraticComplexity_matMul_rosowski_odd_le F 13 13 13 1261 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003891
