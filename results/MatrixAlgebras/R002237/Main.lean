import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 5` matrix by
a `5 × 6` matrix with at most `162` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002237

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 5, 6⟩` is at most `162`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 5 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 162 :=
  totalComplexity_matMul_le F 3 5 6 162 (by norm_num) (by norm_num)

end MatrixAlgebras.R002237
