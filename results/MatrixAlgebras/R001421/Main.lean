import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 4` matrix by
a `4 × 11` matrix with at most `154` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001421

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 4, 11⟩` is at most `154`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 4 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 154 :=
  totalComplexity_matMul_le F 2 4 11 154 (by norm_num) (by norm_num)

end MatrixAlgebras.R001421
