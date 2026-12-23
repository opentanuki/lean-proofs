import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a quadratic algorithm multiplies a `14 × 14` matrix by a `14 × 14` matrix with
at most `1568` products of linear forms. Winograd's commutative algorithm uses `1568`. -/

namespace MatrixAlgebras.R003910

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨14, 14, 14⟩` is at most `1568`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 14 14 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 1568 :=
  quadraticComplexity_matMul_winograd_le F 14 14 14 1568 (by norm_num) (by norm_num)

end MatrixAlgebras.R003910
