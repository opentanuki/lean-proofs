import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 11` matrix by
a `11 × 12` matrix with at most `504` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000679

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 11, 12⟩` is at most `504`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 11 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 504 :=
  totalComplexity_matMul_le F 2 11 12 504 (by norm_num) (by norm_num)

end MatrixAlgebras.R000679
