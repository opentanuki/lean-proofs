import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `4 × 5` matrix by
a `5 × 5` matrix with at most `180` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002348

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨4, 5, 5⟩` is at most `180`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 4 5 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 180 :=
  totalComplexity_matMul_le F 4 5 5 180 (by norm_num) (by norm_num)

end MatrixAlgebras.R002348
