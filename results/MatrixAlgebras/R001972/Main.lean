import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 17` matrix by
a `17 × 17` matrix with at most `1683` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001972

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 17, 17⟩` is at most
`1683`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 17 17 : Tensor _ _ _ F).bilinearPolynomial ≤ 1683 :=
  totalComplexity_matMul_le F 3 17 17 1683 (by norm_num) (by norm_num)

end MatrixAlgebras.R001972
