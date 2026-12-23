import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 8` matrix by
a `8 × 10` matrix with at most `300` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001789

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 8, 10⟩` is at most `300`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 8 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 300 :=
  totalComplexity_matMul_le F 2 8 10 300 (by norm_num) (by norm_num)

end MatrixAlgebras.R001789
