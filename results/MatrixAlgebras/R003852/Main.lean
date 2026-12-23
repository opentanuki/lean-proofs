import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a quadratic algorithm multiplies a `10 × 10` matrix by a `10 × 10` matrix with
at most `600` products of linear forms. Winograd's commutative algorithm uses `600`. -/

namespace MatrixAlgebras.R003852

open OpenTanuki StraightLine

/-- Over every field, the quadratic complexity of `⟨10, 10, 10⟩` is at most `600`. -/
theorem main (F : Type*) [Field F] :
    quadraticComplexity (Tensor.matMul 10 10 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 600 :=
  quadraticComplexity_matMul_winograd_le F 10 10 10 600 (by norm_num) (by norm_num)

end MatrixAlgebras.R003852
