import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `7 × 7` matrix by
a `7 × 8` matrix with at most `728` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002525

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨7, 7, 8⟩` is at most `728`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 7 7 8 : Tensor _ _ _ F).bilinearPolynomial ≤ 728 :=
  totalComplexity_matMul_le F 7 7 8 728 (by norm_num) (by norm_num)

end MatrixAlgebras.R002525
