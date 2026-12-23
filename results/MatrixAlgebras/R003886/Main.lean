import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `13 × 13` matrix by a `13 × 13` matrix
with at most `4225` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003886

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨13, 13, 13⟩` is at most `4225`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 13 13 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 4225 :=
  totalComplexity_matMul_le F 13 13 13 4225 (by norm_num) (by norm_num)

end MatrixAlgebras.R003886
