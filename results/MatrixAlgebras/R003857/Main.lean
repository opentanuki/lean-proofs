import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `11 × 11` matrix by a `11 × 11` matrix
with at most `2541` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003857

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨11, 11, 11⟩` is at most `2541`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 11 11 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 2541 :=
  totalComplexity_matMul_le F 11 11 11 2541 (by norm_num) (by norm_num)

end MatrixAlgebras.R003857
