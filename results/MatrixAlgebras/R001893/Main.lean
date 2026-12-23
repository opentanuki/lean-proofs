import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 9` matrix by
a `9 × 16` matrix with at most `544` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001893

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 9, 16⟩` is at most `544`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 9 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 544 :=
  totalComplexity_matMul_le F 2 9 16 544 (by norm_num) (by norm_num)

end MatrixAlgebras.R001893
