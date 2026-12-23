import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `7 × 10` matrix by
a `10 × 13` matrix with at most `1729` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R002476

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨7, 10, 13⟩` is at most
`1729`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 7 10 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 1729 :=
  totalComplexity_matMul_le F 7 10 13 1729 (by norm_num) (by norm_num)

end MatrixAlgebras.R002476
