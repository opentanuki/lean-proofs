import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 15` matrix by
a `15 × 15` matrix with at most `870` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R000769

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 15, 15⟩` is at most `870`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 15 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 870 :=
  totalComplexity_matMul_le F 2 15 15 870 (by norm_num) (by norm_num)

end MatrixAlgebras.R000769
