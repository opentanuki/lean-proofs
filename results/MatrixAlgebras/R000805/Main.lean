import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 19` matrix by
a `19 × 19` matrix with at most `1406` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R000805

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 19, 19⟩` is at most
`1406`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 19 19 : Tensor _ _ _ F).bilinearPolynomial ≤ 1406 :=
  totalComplexity_matMul_le F 2 19 19 1406 (by norm_num) (by norm_num)

end MatrixAlgebras.R000805
