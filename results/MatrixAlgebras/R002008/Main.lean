import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 21` matrix by
a `21 × 21` matrix with at most `2583` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R002008

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 21, 21⟩` is at most
`2583`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 21 21 : Tensor _ _ _ F).bilinearPolynomial ≤ 2583 :=
  totalComplexity_matMul_le F 3 21 21 2583 (by norm_num) (by norm_num)

end MatrixAlgebras.R002008
