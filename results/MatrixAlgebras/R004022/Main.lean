import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a quadratic algorithm multiplies a `9 × 9` matrix by a `9 × 9` matrix with at
most `441` products of linear forms. Rosowski's commutative algorithm uses `441`. -/

namespace MatrixAlgebras.R004022

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨9, 9, 9⟩` is at most `441`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 9 9 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 441 :=
  quadraticComplexity_matMul_rosowski_odd_le F 9 9 9 441 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R004022
