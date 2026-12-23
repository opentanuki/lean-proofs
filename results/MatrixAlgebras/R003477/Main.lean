import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 3` matrix by
a `3 × 3` matrix with at most `45` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R003477

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 3, 3⟩` is at most `45`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 3 3 : Tensor _ _ _ F).bilinearPolynomial ≤ 45 :=
  totalComplexity_matMul_le F 3 3 3 45 (by norm_num) (by norm_num)

end MatrixAlgebras.R003477
