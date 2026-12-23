import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 11` matrix by
a `11 × 16` matrix with at most `672` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000707

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 11, 16⟩` is at most `672`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 11 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 672 :=
  totalComplexity_matMul_le F 2 11 16 672 (by norm_num) (by norm_num)

end MatrixAlgebras.R000707
