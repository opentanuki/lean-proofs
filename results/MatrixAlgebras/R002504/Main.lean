import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `7 × 7` matrix by
a `7 × 13` matrix with at most `1183` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002504

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨7, 7, 13⟩` is at most `1183`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 7 7 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 1183 :=
  totalComplexity_matMul_le F 7 7 13 1183 (by norm_num) (by norm_num)

end MatrixAlgebras.R002504
