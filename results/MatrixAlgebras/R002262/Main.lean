import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 6` matrix by
a `6 × 6` matrix with at most `198` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002262

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 6, 6⟩` is at most `198`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 6 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 198 :=
  totalComplexity_matMul_le F 3 6 6 198 (by norm_num) (by norm_num)

end MatrixAlgebras.R002262
