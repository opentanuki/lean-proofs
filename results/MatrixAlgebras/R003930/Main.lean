import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `16 × 16` matrix by a `16 × 16` matrix
with at most `7936` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003930

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨16, 16, 16⟩` is at most `7936`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 16 16 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 7936 :=
  totalComplexity_matMul_le F 16 16 16 7936 (by norm_num) (by norm_num)

end MatrixAlgebras.R003930
