import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `2 × 2` matrix by a `2 × 2` matrix with
at most `12` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003942

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨2, 2, 2⟩` is at most `12`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 2 2 2 : Tensor _ _ _ F).bilinearPolynomial ≤ 12 :=
  totalComplexity_matMul_le F 2 2 2 12 (by norm_num) (by norm_num)

end MatrixAlgebras.R003942
