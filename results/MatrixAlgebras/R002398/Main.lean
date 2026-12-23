import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `4 × 7` matrix by
a `7 × 9` matrix with at most `468` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002398

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨4, 7, 9⟩` is at most `468`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 4 7 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 468 :=
  totalComplexity_matMul_le F 4 7 9 468 (by norm_num) (by norm_num)

end MatrixAlgebras.R002398
