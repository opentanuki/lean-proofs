import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a quadratic algorithm multiplies a `12 × 12` matrix by a `12 × 12` matrix with
at most `1008` products of linear forms. Winograd's commutative algorithm uses `1008`. -/

namespace MatrixAlgebras.R003880

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨12, 12, 12⟩` is at most `1008`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 12 12 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 1008 :=
  quadraticComplexity_matMul_winograd_le F 12 12 12 1008 (by norm_num) (by norm_num)

end MatrixAlgebras.R003880
