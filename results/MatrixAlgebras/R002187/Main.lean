import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 4` matrix by
a `4 × 7` matrix with at most `147` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002187

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 4, 7⟩` is at most `147`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 4 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 147 :=
  totalComplexity_matMul_le F 3 4 7 147 (by norm_num) (by norm_num)

end MatrixAlgebras.R002187
