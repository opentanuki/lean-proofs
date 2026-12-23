import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `15 × 15` matrix by a `15 × 15` matrix
with at most `6525` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003916

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨15, 15, 15⟩` is at most `6525`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 15 15 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 6525 :=
  totalComplexity_matMul_le F 15 15 15 6525 (by norm_num) (by norm_num)

end MatrixAlgebras.R003916
