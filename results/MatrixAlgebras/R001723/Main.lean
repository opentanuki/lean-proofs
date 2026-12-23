import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 7` matrix by
a `7 × 15` matrix with at most `390` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001723

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 7, 15⟩` is at most `390`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 7 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 390 :=
  totalComplexity_matMul_le F 2 7 15 390 (by norm_num) (by norm_num)

end MatrixAlgebras.R001723
