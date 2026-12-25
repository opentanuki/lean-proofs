import OpenTanuki.Algebra.NaiveBounds
import Catalogue.GrassmannianCohomologyAlgebras

/-! Over every commutative ring `R` with the strong rank condition, multiplication in the cohomology
ring `H^*(Gr(k, n); R)`, for `k ≤ n`, has tensor rank at most `C(n, k)²`: one product for each pair
of basis elements of the algebra, which has dimension `C(n, k)`. -/

namespace GrassmannianCohomologyAlgebras.R008080

open OpenTanuki Catalogue Module

/-- For `k ≤ n`, the dimension `C(n, k)` of `H^*(Gr(k, n); R)` written with factorials. -/
theorem dim_eq (k n : ℕ) (hk : k ≤ n) :
    n.choose k = Nat.factorial n / (Nat.factorial k * Nat.factorial (n - k)) :=
  Nat.choose_eq_factorial_div_factorial hk

/-- Over every commutative ring `R` with the strong rank condition, multiplication in the cohomology
ring `H^*(Gr(k, n); R)`, for `k ≤ n`, has tensor rank at most `C(n, k)²`. -/
theorem main (k n : ℕ) (hk : k ≤ n) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (grassmannianCohomologyMultiplication k n R) ≤
      (Nat.factorial n / (Nat.factorial k * Nat.factorial (n - k))) * (Nat.factorial n / (Nat.factorial k * Nat.factorial (n - k))) := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := GrassmannianCohomologyAlgebras k n R)
  rw [finrank_eq_of_basis (Catalogue.GrassmannianCohomologyAlgebras.basis k n R)] at h
  rw [← dim_eq k n hk]
  exact h

end GrassmannianCohomologyAlgebras.R008080
