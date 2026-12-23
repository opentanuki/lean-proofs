import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 3` matrix by
a `3 × 5` matrix with at most `75` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002053

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 3, 5⟩` is at most `75`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 3 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 75 :=
  totalComplexity_matMul_le F 3 3 5 75 (by norm_num) (by norm_num)

end MatrixAlgebras.R002053
