import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 17` matrix by
a `17 × 17` matrix with at most `1122` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R000787

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 17, 17⟩` is at most
`1122`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 17 17 : Tensor _ _ _ F).bilinearPolynomial ≤ 1122 :=
  totalComplexity_matMul_le F 2 17 17 1122 (by norm_num) (by norm_num)

end MatrixAlgebras.R000787
