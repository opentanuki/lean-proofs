import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `5 × 6` matrix by
a `6 × 6` matrix with at most `330` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002437

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨5, 6, 6⟩` is at most `330`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 5 6 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 330 :=
  totalComplexity_matMul_le F 5 6 6 330 (by norm_num) (by norm_num)

end MatrixAlgebras.R002437
