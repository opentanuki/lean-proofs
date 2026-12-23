import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 19` matrix by
a `19 × 19` matrix with at most `2109` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001990

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 19, 19⟩` is at most
`2109`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 19 19 : Tensor _ _ _ F).bilinearPolynomial ≤ 2109 :=
  totalComplexity_matMul_le F 3 19 19 2109 (by norm_num) (by norm_num)

end MatrixAlgebras.R001990
