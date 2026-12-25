import OpenTanuki.Algebra.NaiveBounds
import Catalogue.EvenCliffordAlgebras

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the even
Clifford algebra `Cl⁺_{p,q,r}(R)` has tensor rank at most `4 ^ (p + q + r - 1)`: one product for
each pair of basis elements of the algebra, which has dimension `2 ^ (p + q + r - 1)`. -/

namespace EvenCliffordAlgebras.R008016

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the even
Clifford algebra `Cl⁺_{p,q,r}(R)` has tensor rank at most `4 ^ (p + q + r - 1)`. -/
theorem main (p q r : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (evenCliffordProduct p q r R) ≤ (2 ^ (p + q + r - 1)) * (2 ^ (p + q + r - 1)) := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := EvenCliffordAlgebras p q r R)
  rw [finrank_eq_of_basis (Catalogue.EvenCliffordAlgebras.basis p q r R)] at h
  exact h

end EvenCliffordAlgebras.R008016
