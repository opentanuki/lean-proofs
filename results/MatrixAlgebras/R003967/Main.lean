import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `6 × 6` matrix by a `6 × 6` matrix with
at most `396` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003967

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨6, 6, 6⟩` is at most `396`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 6 6 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 396 :=
  totalComplexity_matMul_le F 6 6 6 396 (by norm_num) (by norm_num)

end MatrixAlgebras.R003967
