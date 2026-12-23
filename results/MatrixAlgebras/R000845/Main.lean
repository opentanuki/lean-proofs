import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 2` matrix by
a `2 × 14` matrix with at most `84` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000845

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 2, 14⟩` is at most `84`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 2 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 84 :=
  totalComplexity_matMul_le F 2 2 14 84 (by norm_num) (by norm_num)

end MatrixAlgebras.R000845
