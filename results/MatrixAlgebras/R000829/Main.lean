import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 2` matrix by
a `2 × 12` matrix with at most `72` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000829

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 2, 12⟩` is at most `72`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 2 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 72 :=
  totalComplexity_matMul_le F 2 2 12 72 (by norm_num) (by norm_num)

end MatrixAlgebras.R000829
