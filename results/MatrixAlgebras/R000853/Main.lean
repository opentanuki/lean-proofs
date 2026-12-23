import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 2` matrix by
a `2 × 15` matrix with at most `90` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000853

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 2, 15⟩` is at most `90`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 2 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 90 :=
  totalComplexity_matMul_le F 2 2 15 90 (by norm_num) (by norm_num)

end MatrixAlgebras.R000853
