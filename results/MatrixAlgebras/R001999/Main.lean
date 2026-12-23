import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 20` matrix by
a `20 × 20` matrix with at most `2340` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001999

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 20, 20⟩` is at most
`2340`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 20 20 : Tensor _ _ _ F).bilinearPolynomial ≤ 2340 :=
  totalComplexity_matMul_le F 3 20 20 2340 (by norm_num) (by norm_num)

end MatrixAlgebras.R001999
