import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 2` matrix by
a `2 × 16` matrix with at most `96` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000861

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 2, 16⟩` is at most `96`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 2 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 96 :=
  totalComplexity_matMul_le F 2 2 16 96 (by norm_num) (by norm_num)

end MatrixAlgebras.R000861
