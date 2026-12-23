import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 3` matrix by
a `3 × 7` matrix with at most `70` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R001317

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 3, 7⟩` is at most `70`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 3 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 70 :=
  totalComplexity_matMul_le F 2 3 7 70 (by norm_num) (by norm_num)

end MatrixAlgebras.R001317
