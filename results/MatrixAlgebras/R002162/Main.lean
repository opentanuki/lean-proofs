import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 4` matrix by
a `4 × 6` matrix with at most `126` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002162

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 4, 6⟩` is at most `126`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 4 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 126 :=
  totalComplexity_matMul_le F 3 4 6 126 (by norm_num) (by norm_num)

end MatrixAlgebras.R002162
