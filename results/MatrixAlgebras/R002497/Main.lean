import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `7 × 11` matrix by
a `11 × 16` matrix with at most `2352` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R002497

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨7, 11, 16⟩` is at most
`2352`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 7 11 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 2352 :=
  totalComplexity_matMul_le F 7 11 16 2352 (by norm_num) (by norm_num)

end MatrixAlgebras.R002497
