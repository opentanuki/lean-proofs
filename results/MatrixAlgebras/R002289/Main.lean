import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 9` matrix by
a `9 × 9` matrix with at most `459` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002289

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 9, 9⟩` is at most `459`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 9 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 459 :=
  totalComplexity_matMul_le F 3 9 9 459 (by norm_num) (by norm_num)

end MatrixAlgebras.R002289
