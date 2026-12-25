import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ExteriorAlgebras

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the exterior
algebra `Λ(R^n)` has tensor rank at most `4 ^ n`: one product for each pair of basis elements of the
algebra, which has dimension `2 ^ n`. -/

namespace ExteriorAlgebras.R008023

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the exterior
algebra `Λ(R^n)` has tensor rank at most `4 ^ n`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (exteriorProduct n R) ≤ (2 ^ n) * (2 ^ n) := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := ExteriorAlgebras n R)
  rw [finrank_eq_of_basis (Catalogue.ExteriorAlgebras.basis n R)] at h
  exact h

end ExteriorAlgebras.R008023
