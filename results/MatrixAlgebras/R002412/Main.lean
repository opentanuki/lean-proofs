import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `5 × 5` matrix by
a `5 × 6` matrix with at most `270` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002412

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨5, 5, 6⟩` is at most `270`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 5 5 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 270 :=
  totalComplexity_matMul_le F 5 5 6 270 (by norm_num) (by norm_num)

end MatrixAlgebras.R002412
