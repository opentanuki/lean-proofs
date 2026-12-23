import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a quadratic algorithm multiplies a `15 × 15` matrix by a `15 × 15` matrix with
at most `1905` products of linear forms. Rosowski's commutative algorithm uses `1905`. -/

namespace MatrixAlgebras.R003921

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨15, 15, 15⟩` is at most `1905`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 15 15 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 1905 :=
  quadraticComplexity_matMul_rosowski_odd_le F 15 15 15 1905 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003921
