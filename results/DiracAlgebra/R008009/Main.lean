import OpenTanuki.Algebra.NaiveBounds
import Catalogue.DiracAlgebra

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the Dirac
algebra `Cl_{1,3}(R)` has tensor rank at most `256`: one product for each pair of basis elements of
the algebra, which has dimension `16`. -/

namespace DiracAlgebra.R008009

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the Dirac
algebra `Cl_{1,3}(R)` has tensor rank at most `256`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (diracAlgebraProduct R) ≤ 16 * 16 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := DiracAlgebra R)
  rw [finrank_eq_of_basis (Catalogue.DiracAlgebra.basis R)] at h
  exact h

end DiracAlgebra.R008009
