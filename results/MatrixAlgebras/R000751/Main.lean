import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 13` matrix by
a `13 × 13` matrix with at most `650` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000751

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 13, 13⟩` is at most `650`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 13 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 650 :=
  totalComplexity_matMul_le F 2 13 13 650 (by norm_num) (by norm_num)

end MatrixAlgebras.R000751
