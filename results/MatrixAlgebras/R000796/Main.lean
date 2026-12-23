import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 18` matrix by
a `18 × 18` matrix with at most `1260` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R000796

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 18, 18⟩` is at most
`1260`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 18 18 : Tensor _ _ _ F).bilinearPolynomial ≤ 1260 :=
  totalComplexity_matMul_le F 2 18 18 1260 (by norm_num) (by norm_num)

end MatrixAlgebras.R000796
