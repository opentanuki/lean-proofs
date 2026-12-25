import OpenTanuki.Algebra.NaiveBounds
import Catalogue.BicomplexNumbers

/-! Over every commutative ring with the strong rank condition, which every nonzero
commutative ring has, bicomplex multiplication has tensor rank at most `16`: expanding both
factors in the basis `1, i₁, i₂, j` writes the product with one multiplication for each pair of
basis elements. -/

namespace BicomplexNumbers.R009005

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, bicomplex
multiplication has tensor rank at most `4 · 4 = 16`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (bicomplexMultiplication R) ≤ 16 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := BicomplexNumbers R)
  rw [finrank_eq_of_basis (BicomplexNumbers.basis R)] at h
  exact h

end BicomplexNumbers.R009005
