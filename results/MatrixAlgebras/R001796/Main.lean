import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 8` matrix by
a `8 × 11` matrix with at most `330` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001796

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 8, 11⟩` is at most `330`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 8 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 330 :=
  totalComplexity_matMul_le F 2 8 11 330 (by norm_num) (by norm_num)

end MatrixAlgebras.R001796
