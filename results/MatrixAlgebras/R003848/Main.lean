import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `10 × 10` matrix by a `10 × 10` matrix
with at most `1900` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003848

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨10, 10, 10⟩` is at most `1900`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 10 10 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 1900 :=
  totalComplexity_matMul_le F 10 10 10 1900 (by norm_num) (by norm_num)

end MatrixAlgebras.R003848
