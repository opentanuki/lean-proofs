import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 21` matrix by
a `21 × 21` matrix with at most `1722` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001018

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 21, 21⟩` is at most
`1722`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 21 21 : Tensor _ _ _ F).bilinearPolynomial ≤ 1722 :=
  totalComplexity_matMul_le F 2 21 21 1722 (by norm_num) (by norm_num)

end MatrixAlgebras.R001018
