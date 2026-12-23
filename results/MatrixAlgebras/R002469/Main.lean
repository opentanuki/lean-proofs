import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `6 × 7` matrix by
a `7 × 13` matrix with at most `1014` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002469

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨6, 7, 13⟩` is at most `1014`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 6 7 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 1014 :=
  totalComplexity_matMul_le F 6 7 13 1014 (by norm_num) (by norm_num)

end MatrixAlgebras.R002469
