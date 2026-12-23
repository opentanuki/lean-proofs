import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 22` matrix by
a `22 × 22` matrix with at most `2838` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R002017

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 22, 22⟩` is at most
`2838`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 22 22 : Tensor _ _ _ F).bilinearPolynomial ≤ 2838 :=
  totalComplexity_matMul_le F 3 22 22 2838 (by norm_num) (by norm_num)

end MatrixAlgebras.R002017
