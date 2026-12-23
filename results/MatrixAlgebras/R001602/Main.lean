import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 5` matrix by
a `5 × 6` matrix with at most `108` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001602

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 5, 6⟩` is at most `108`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 5 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 108 :=
  totalComplexity_matMul_le F 2 5 6 108 (by norm_num) (by norm_num)

end MatrixAlgebras.R001602
