import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 4` matrix by
a `4 × 10` matrix with at most `140` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001412

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 4, 10⟩` is at most `140`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 4 10 : Tensor _ _ _ F).bilinearPolynomial ≤ 140 :=
  totalComplexity_matMul_le F 2 4 10 140 (by norm_num) (by norm_num)

end MatrixAlgebras.R001412
