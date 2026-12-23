import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a quadratic algorithm multiplies a `8 × 8` matrix by a `8 × 8` matrix with at
most `320` products of linear forms. Winograd's commutative algorithm uses `320`. -/

namespace MatrixAlgebras.R004008

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨8, 8, 8⟩` is at most `320`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 8 8 8 : Tensor _ _ _ F).bilinearPolynomial ≤ 320 :=
  quadraticComplexity_matMul_winograd_le F 8 8 8 320 (by norm_num) (by norm_num)

end MatrixAlgebras.R004008
