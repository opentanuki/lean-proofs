import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 7` matrix by
a `7 × 7` matrix with at most `182` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001730

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 7, 7⟩` is at most `182`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 7 7 : Tensor _ _ _ F).bilinearPolynomial ≤ 182 :=
  totalComplexity_matMul_le F 2 7 7 182 (by norm_num) (by norm_num)

end MatrixAlgebras.R001730
