import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `5 × 10` matrix by
a `10 × 15` matrix with at most `1425` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R002405

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨5, 10, 15⟩` is at most
`1425`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 5 10 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 1425 :=
  totalComplexity_matMul_le F 5 10 15 1425 (by norm_num) (by norm_num)

end MatrixAlgebras.R002405
