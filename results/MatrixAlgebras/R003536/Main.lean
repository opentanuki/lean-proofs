import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `4 × 4` matrix by
a `4 × 4` matrix with at most `252` additions, subtractions, products, and scalar multiplications.
The schoolbook program uses `112` operations. -/

namespace MatrixAlgebras.R003536

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨4, 4, 4⟩` is at most `252`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 4 4 4 : Tensor _ _ _ F).bilinearPolynomial ≤ 252 :=
  totalComplexity_matMul_le F 4 4 4 252 (by norm_num) (by norm_num)

end MatrixAlgebras.R003536
