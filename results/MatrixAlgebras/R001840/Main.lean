import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 9` matrix by
a `9 × 11` matrix with at most `374` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001840

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 9, 11⟩` is at most `374`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 9 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 374 :=
  totalComplexity_matMul_le F 2 9 11 374 (by norm_num) (by norm_num)

end MatrixAlgebras.R001840
