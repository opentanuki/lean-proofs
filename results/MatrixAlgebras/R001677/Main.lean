import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 7` matrix by
a `7 × 10` matrix with at most `260` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001677

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 7, 10⟩` is at most `260`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 7 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 260 :=
  totalComplexity_matMul_le F 2 7 10 260 (by norm_num) (by norm_num)

end MatrixAlgebras.R001677
