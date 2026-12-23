import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 7` matrix by
a `7 × 9` matrix with at most `234` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001764

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 7, 9⟩` is at most `234`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 7 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 234 :=
  totalComplexity_matMul_le F 2 7 9 234 (by norm_num) (by norm_num)

end MatrixAlgebras.R001764
