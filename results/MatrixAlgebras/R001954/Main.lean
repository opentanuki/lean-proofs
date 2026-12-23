import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 15` matrix by
a `15 × 15` matrix with at most `1305` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001954

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 15, 15⟩` is at most
`1305`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 15 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 1305 :=
  totalComplexity_matMul_le F 3 15 15 1305 (by norm_num) (by norm_num)

end MatrixAlgebras.R001954
