import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 2` matrix by
a `2 × 10` matrix with at most `60` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000813

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 2, 10⟩` is at most `60`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 2 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 60 :=
  totalComplexity_matMul_le F 2 2 10 60 (by norm_num) (by norm_num)

end MatrixAlgebras.R000813
