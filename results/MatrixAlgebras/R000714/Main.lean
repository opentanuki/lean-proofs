import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 12` matrix by
a `12 × 12` matrix with at most `552` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000714

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 12, 12⟩` is at most `552`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 12 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 552 :=
  totalComplexity_matMul_le F 2 12 12 552 (by norm_num) (by norm_num)

end MatrixAlgebras.R000714
