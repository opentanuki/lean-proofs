import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `5 × 8` matrix by
a `8 × 13` matrix with at most `975` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002462

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨5, 8, 13⟩` is at most `975`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 5 8 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 975 :=
  totalComplexity_matMul_le F 5 8 13 975 (by norm_num) (by norm_num)

end MatrixAlgebras.R002462
