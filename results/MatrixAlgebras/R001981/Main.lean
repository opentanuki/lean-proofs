import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 18` matrix by
a `18 × 18` matrix with at most `1890` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001981

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 18, 18⟩` is at most
`1890`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 18 18 : Tensor _ _ _ F).bilinearPolynomial ≤ 1890 :=
  totalComplexity_matMul_le F 3 18 18 1890 (by norm_num) (by norm_num)

end MatrixAlgebras.R001981
