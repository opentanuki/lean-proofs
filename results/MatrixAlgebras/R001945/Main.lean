import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 14` matrix by
a `14 × 14` matrix with at most `1134` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001945

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 14, 14⟩` is at most
`1134`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 14 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 1134 :=
  totalComplexity_matMul_le F 3 14 14 1134 (by norm_num) (by norm_num)

end MatrixAlgebras.R001945
