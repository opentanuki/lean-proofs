import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 7` matrix by
a `7 × 13` matrix with at most `338` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001716

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 7, 13⟩` is at most `338`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 7 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 338 :=
  totalComplexity_matMul_le F 2 7 13 338 (by norm_num) (by norm_num)

end MatrixAlgebras.R001716
