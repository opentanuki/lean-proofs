import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 2` matrix by
a `2 × 9` matrix with at most `54` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001000

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 2, 9⟩` is at most `54`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 2 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 54 :=
  totalComplexity_matMul_le F 2 2 9 54 (by norm_num) (by norm_num)

end MatrixAlgebras.R001000
