import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `7 × 7` matrix by
a `7 × 16` matrix with at most `1456` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002518

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨7, 7, 16⟩` is at most `1456`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 7 7 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 1456 :=
  totalComplexity_matMul_le F 7 7 16 1456 (by norm_num) (by norm_num)

end MatrixAlgebras.R002518
