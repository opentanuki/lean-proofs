import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 10` matrix by
a `10 × 15` matrix with at most `570` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000656

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 10, 15⟩` is at most `570`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 10 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 570 :=
  totalComplexity_matMul_le F 2 10 15 570 (by norm_num) (by norm_num)

end MatrixAlgebras.R000656
