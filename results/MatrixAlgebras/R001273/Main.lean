import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 3` matrix by
a `3 × 5` matrix with at most `50` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001273

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 3, 5⟩` is at most `50`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 3 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 50 :=
  totalComplexity_matMul_le F 2 3 5 50 (by norm_num) (by norm_num)

end MatrixAlgebras.R001273
