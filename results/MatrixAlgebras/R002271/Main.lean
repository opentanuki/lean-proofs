import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 7` matrix by
a `7 × 7` matrix with at most `273` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002271

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 7, 7⟩` is at most `273`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 7 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 273 :=
  totalComplexity_matMul_le F 3 7 7 273 (by norm_num) (by norm_num)

end MatrixAlgebras.R002271
