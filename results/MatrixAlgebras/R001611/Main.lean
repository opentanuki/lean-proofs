import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 5` matrix by
a `5 × 9` matrix with at most `162` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001611

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 5, 9⟩` is at most `162`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 5 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 162 :=
  totalComplexity_matMul_le F 2 5 9 162 (by norm_num) (by norm_num)

end MatrixAlgebras.R001611
