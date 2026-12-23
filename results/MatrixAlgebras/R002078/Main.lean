import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 3` matrix by
a `3 × 6` matrix with at most `90` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002078

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 3, 6⟩` is at most `90`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 3 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 90 :=
  totalComplexity_matMul_le F 3 3 6 90 (by norm_num) (by norm_num)

end MatrixAlgebras.R002078
