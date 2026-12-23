import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 4` matrix by
a `4 × 7` matrix with at most `98` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001509

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 4, 7⟩` is at most `98`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 4 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 98 :=
  totalComplexity_matMul_le F 2 4 7 98 (by norm_num) (by norm_num)

end MatrixAlgebras.R001509
