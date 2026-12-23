import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 9` matrix by
a `9 × 14` matrix with at most `476` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001879

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 9, 14⟩` is at most `476`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 9 14 : Tensor _ _ _ F).bilinearPolynomial ≤ 476 :=
  totalComplexity_matMul_le F 2 9 14 476 (by norm_num) (by norm_num)

end MatrixAlgebras.R001879
