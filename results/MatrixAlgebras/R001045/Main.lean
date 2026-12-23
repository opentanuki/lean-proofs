import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 24` matrix by
a `24 × 24` matrix with at most `2256` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001045

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 24, 24⟩` is at most
`2256`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 24 24 : Tensor _ _ _ F).bilinearPolynomial ≤ 2256 :=
  totalComplexity_matMul_le F 2 24 24 2256 (by norm_num) (by norm_num)

end MatrixAlgebras.R001045
