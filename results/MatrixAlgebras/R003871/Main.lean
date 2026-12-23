import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `12 × 12` matrix by a `12 × 12` matrix
with at most `3312` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003871

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨12, 12, 12⟩` is at most `3312`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 12 12 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 3312 :=
  totalComplexity_matMul_le F 12 12 12 3312 (by norm_num) (by norm_num)

end MatrixAlgebras.R003871
