import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `7 × 9` matrix by
a `9 × 13` matrix with at most `1547` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002539

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨7, 9, 13⟩` is at most `1547`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 7 9 13 : Tensor _ _ _ F).bilinearPolynomial ≤ 1547 :=
  totalComplexity_matMul_le F 7 9 13 1547 (by norm_num) (by norm_num)

end MatrixAlgebras.R002539
