import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `4 × 6` matrix by
a `6 × 6` matrix with at most `264` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002373

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨4, 6, 6⟩` is at most `264`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 4 6 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 264 :=
  totalComplexity_matMul_le F 4 6 6 264 (by norm_num) (by norm_num)

end MatrixAlgebras.R002373
