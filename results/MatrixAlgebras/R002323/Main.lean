import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `4 × 4` matrix by
a `4 × 6` matrix with at most `168` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002323

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨4, 4, 6⟩` is at most `168`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 4 4 6 : Tensor _ _ _ F).bilinearPolynomial ≤ 168 :=
  totalComplexity_matMul_le F 4 4 6 168 (by norm_num) (by norm_num)

end MatrixAlgebras.R002323
