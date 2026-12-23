import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `7 × 7` matrix by
a `7 × 15` matrix with at most `1365` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002511

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨7, 7, 15⟩` is at most `1365`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 7 7 15 : Tensor _ _ _ F).bilinearPolynomial ≤ 1365 :=
  totalComplexity_matMul_le F 7 7 15 1365 (by norm_num) (by norm_num)

end MatrixAlgebras.R002511
