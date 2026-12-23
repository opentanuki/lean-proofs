import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `5 × 5` matrix by
a `5 × 5` matrix with at most `225` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R003562

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨5, 5, 5⟩` is at most `225`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 5 5 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 225 :=
  totalComplexity_matMul_le F 5 5 5 225 (by norm_num) (by norm_num)

end MatrixAlgebras.R003562
