import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 16` matrix by
a `16 × 16` matrix with at most `992` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000778

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 16, 16⟩` is at most `992`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 16 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 992 :=
  totalComplexity_matMul_le F 2 16 16 992 (by norm_num) (by norm_num)

end MatrixAlgebras.R000778
