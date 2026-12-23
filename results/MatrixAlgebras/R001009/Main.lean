import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 20` matrix by
a `20 × 20` matrix with at most `1560` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001009

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 20, 20⟩` is at most
`1560`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 20 20 : Tensor _ _ _ F).bilinearPolynomial ≤ 1560 :=
  totalComplexity_matMul_le F 2 20 20 1560 (by norm_num) (by norm_num)

end MatrixAlgebras.R001009
