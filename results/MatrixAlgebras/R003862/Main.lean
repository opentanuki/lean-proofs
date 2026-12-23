import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a quadratic algorithm multiplies a `11 × 11` matrix by a `11 × 11` matrix with
at most `781` products of linear forms. Rosowski's commutative algorithm uses `781`. -/

namespace MatrixAlgebras.R003862

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨11, 11, 11⟩` is at most `781`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 11 11 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 781 :=
  quadraticComplexity_matMul_rosowski_odd_le F 11 11 11 781 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003862
