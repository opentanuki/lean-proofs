import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `14 × 14` matrix by a `14 × 14` matrix
with at most `5292` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003900

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨14, 14, 14⟩` is at most `5292`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 14 14 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 5292 :=
  totalComplexity_matMul_le F 14 14 14 5292 (by norm_num) (by norm_num)

end MatrixAlgebras.R003900
