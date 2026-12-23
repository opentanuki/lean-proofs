import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a quadratic algorithm multiplies a `6 × 6` matrix by a `6 × 6` matrix with at
most `144` products of linear forms. Winograd's commutative algorithm uses `144`. -/

namespace MatrixAlgebras.R003974

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨6, 6, 6⟩` is at most `144`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 6 6 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 144 :=
  quadraticComplexity_matMul_winograd_le F 6 6 6 144 (by norm_num) (by norm_num)

end MatrixAlgebras.R003974
