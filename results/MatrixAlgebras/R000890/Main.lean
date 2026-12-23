import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 2` matrix by
a `2 × 4` matrix with at most `24` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R000890

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 2, 4⟩` is at most `24`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 2 4 : Tensor _ _ _ F).bilinearPolynomial ≤ 24 :=
  totalComplexity_matMul_le F 2 2 4 24 (by norm_num) (by norm_num)

end MatrixAlgebras.R000890
