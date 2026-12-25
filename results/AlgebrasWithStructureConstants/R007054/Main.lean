import OpenTanuki.Algebra.NaiveBounds
import Catalogue.AlgebrasWithStructureConstants

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the algebra of
dimension `d` with structure constants `c` has tensor rank at most the square of the dimension `d`
of the algebra: expanding both factors in the basis writes the map with one product for each pair of
basis elements. -/

namespace AlgebrasWithStructureConstants.R007054

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the algebra of
dimension `d` with structure constants `c` has tensor rank at most `d ^ 2`: one product for each
pair of basis elements. -/
theorem main (d : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] (c : Fin d → Fin d → Fin d → R) :
    bilinearRank (structureConstantMultiplication d R c) ≤ d ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (structureConstantMultiplication d R c)
  rw [finrank_eq_of_basis (AlgebrasWithStructureConstants.basis d R c)] at h
  exact le_of_le_of_eq h (sq _).symm

end AlgebrasWithStructureConstants.R007054
