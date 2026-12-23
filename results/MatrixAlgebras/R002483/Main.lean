import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `7 × 11` matrix by
a `11 × 11` matrix with at most `1617` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R002483

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨7, 11, 11⟩` is at most
`1617`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 7 11 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 1617 :=
  totalComplexity_matMul_le F 7 11 11 1617 (by norm_num) (by norm_num)

end MatrixAlgebras.R002483
