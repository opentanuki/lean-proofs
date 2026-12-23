import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 23` matrix by
a `23 × 23` matrix with at most `3105` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R002026

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 23, 23⟩` is at most
`3105`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 23 23 : Tensor _ _ _ F).bilinearPolynomial ≤ 3105 :=
  totalComplexity_matMul_le F 3 23 23 3105 (by norm_num) (by norm_num)

end MatrixAlgebras.R002026
