import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `4 × 4` matrix by
a `4 × 4` matrix with at most `112` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R003535

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨4, 4, 4⟩` is at most `112`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 4 4 4 : Tensor _ _ _ F).bilinearPolynomial ≤ 112 :=
  totalComplexity_matMul_le F 4 4 4 112 (by norm_num) (by norm_num)

end MatrixAlgebras.R003535
