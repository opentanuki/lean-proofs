import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `7 × 7` matrix by a `7 × 7` matrix with
at most `637` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003983

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨7, 7, 7⟩` is at most `637`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 7 7 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 637 :=
  totalComplexity_matMul_le F 7 7 7 637 (by norm_num) (by norm_num)

end MatrixAlgebras.R003983
