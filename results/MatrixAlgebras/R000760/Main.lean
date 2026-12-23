import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 14` matrix by
a `14 × 14` matrix with at most `756` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000760

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 14, 14⟩` is at most `756`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 14 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 756 :=
  totalComplexity_matMul_le F 2 14 14 756 (by norm_num) (by norm_num)

end MatrixAlgebras.R000760
