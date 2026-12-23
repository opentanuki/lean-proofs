import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 4` matrix by
a `4 × 5` matrix with at most `105` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002137

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 4, 5⟩` is at most `105`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 4 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 105 :=
  totalComplexity_matMul_le F 3 4 5 105 (by norm_num) (by norm_num)

end MatrixAlgebras.R002137
