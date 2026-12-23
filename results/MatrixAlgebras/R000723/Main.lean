import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 12` matrix by
a `12 × 13` matrix with at most `598` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000723

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 12, 13⟩` is at most `598`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 12 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 598 :=
  totalComplexity_matMul_le F 2 12 13 598 (by norm_num) (by norm_num)

end MatrixAlgebras.R000723
