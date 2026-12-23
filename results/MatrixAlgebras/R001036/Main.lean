import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 23` matrix by
a `23 × 23` matrix with at most `2070` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001036

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 23, 23⟩` is at most
`2070`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 23 23 : Tensor _ _ _ F).bilinearPolynomial ≤ 2070 :=
  totalComplexity_matMul_le F 2 23 23 2070 (by norm_num) (by norm_num)

end MatrixAlgebras.R001036
