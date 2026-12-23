import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 6` matrix by
a `6 × 6` matrix with at most `132` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001661

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 6, 6⟩` is at most `132`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 6 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 132 :=
  totalComplexity_matMul_le F 2 6 6 132 (by norm_num) (by norm_num)

end MatrixAlgebras.R001661
