import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 3` matrix by
a `3 × 4` matrix with at most `60` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002044

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 3, 4⟩` is at most `60`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 3 4 : Tensor _ _ _ F).bilinearPolynomial ≤ 60 :=
  totalComplexity_matMul_le F 3 3 4 60 (by norm_num) (by norm_num)

end MatrixAlgebras.R002044
