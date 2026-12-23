import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 10` matrix by
a `10 × 10` matrix with at most `570` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001909

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 10, 10⟩` is at most `570`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 10 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 570 :=
  totalComplexity_matMul_le F 3 10 10 570 (by norm_num) (by norm_num)

end MatrixAlgebras.R001909
