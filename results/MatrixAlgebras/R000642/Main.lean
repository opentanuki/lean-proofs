import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 10` matrix by
a `10 × 13` matrix with at most `494` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000642

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 10, 13⟩` is at most `494`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 10 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 494 :=
  totalComplexity_matMul_le F 2 10 13 494 (by norm_num) (by norm_num)

end MatrixAlgebras.R000642
