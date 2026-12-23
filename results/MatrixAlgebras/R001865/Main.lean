import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 9` matrix by
a `9 × 12` matrix with at most `408` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001865

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 9, 12⟩` is at most `408`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 9 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 408 :=
  totalComplexity_matMul_le F 2 9 12 408 (by norm_num) (by norm_num)

end MatrixAlgebras.R001865
