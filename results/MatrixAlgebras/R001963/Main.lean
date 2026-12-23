import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 16` matrix by
a `16 × 16` matrix with at most `1488` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001963

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 16, 16⟩` is at most
`1488`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 16 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 1488 :=
  totalComplexity_matMul_le F 3 16 16 1488 (by norm_num) (by norm_num)

end MatrixAlgebras.R001963
