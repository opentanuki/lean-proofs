import OpenTanuki.Algebra.NaiveBounds
import Catalogue.EvenExteriorAlgebras

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the even
exterior algebra `Λ^even(R^n)` has tensor rank at most `4 ^ (n - 1)`: one product for each pair of
basis elements of the algebra, which has dimension `2 ^ (n - 1)`. -/

namespace EvenExteriorAlgebras.R008018

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the even
exterior algebra `Λ^even(R^n)` has tensor rank at most `4 ^ (n - 1)`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (evenExteriorProduct n R) ≤ (2 ^ (n - 1)) * (2 ^ (n - 1)) := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := EvenExteriorAlgebras n R)
  rw [finrank_eq_of_basis (Catalogue.EvenExteriorAlgebras.basis n R)] at h
  exact h

end EvenExteriorAlgebras.R008018
