import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `8 × 8` matrix by a `8 × 8` matrix with
at most `960` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003999

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨8, 8, 8⟩` is at most `960`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 8 8 8 : Tensor _ _ _ F).bilinearPolynomial ≤ 960 :=
  totalComplexity_matMul_le F 8 8 8 960 (by norm_num) (by norm_num)

end MatrixAlgebras.R003999
