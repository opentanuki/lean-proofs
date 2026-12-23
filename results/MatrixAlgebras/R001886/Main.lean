import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 9` matrix by
a `9 × 15` matrix with at most `510` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001886

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 9, 15⟩` is at most `510`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 9 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 510 :=
  totalComplexity_matMul_le F 2 9 15 510 (by norm_num) (by norm_num)

end MatrixAlgebras.R001886
