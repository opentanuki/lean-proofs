import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 10` matrix by
a `10 × 10` matrix with at most `380` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000619

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 10, 10⟩` is at most `380`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 10 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 380 :=
  totalComplexity_matMul_le F 2 10 10 380 (by norm_num) (by norm_num)

end MatrixAlgebras.R000619
