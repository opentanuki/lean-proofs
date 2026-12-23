import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 24` matrix by
a `24 × 24` matrix with at most `3384` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R002035

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 24, 24⟩` is at most
`3384`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 24 24 : Tensor _ _ _ F).bilinearPolynomial ≤ 3384 :=
  totalComplexity_matMul_le F 3 24 24 3384 (by norm_num) (by norm_num)

end MatrixAlgebras.R002035
