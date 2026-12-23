import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 6` matrix by
a `6 × 12` matrix with at most `264` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001636

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 6, 12⟩` is at most `264`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 6 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 264 :=
  totalComplexity_matMul_le F 2 6 12 264 (by norm_num) (by norm_num)

end MatrixAlgebras.R001636
