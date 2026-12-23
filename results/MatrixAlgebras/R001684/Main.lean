import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 7` matrix by
a `7 × 11` matrix with at most `286` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001684

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 7, 11⟩` is at most `286`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 7 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 286 :=
  totalComplexity_matMul_le F 2 7 11 286 (by norm_num) (by norm_num)

end MatrixAlgebras.R001684
