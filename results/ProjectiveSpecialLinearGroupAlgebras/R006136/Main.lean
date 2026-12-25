import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ProjectiveSpecialLinearGroupAlgebras
import Catalogue.RankHelpers.ProjectiveSpecialLinearGroups
/-! Over every field, multiplication in `F[PSL_(n+1)(q)]`, for a finite field `K` with `q` elements,
has tensor rank at least `q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1)`. The algebra is
unital of dimension `q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1)`, so every element is
the product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace ProjectiveSpecialLinearGroupAlgebras.R006136

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[PSL_(n+1)(q)]`, for a finite field `K` with `q`
elements, has tensor rank at least `q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1)`. -/
theorem main (n : ℕ) (K : Type*) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (F : Type*)
    [Field F] :
    (q ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ (i + 1) - 1)) / Nat.gcd (n + 1) (q - 1) ≤
      bilinearRank (projectiveSpecialLinearGroupAlgebraMultiplication n K F) := by
  have h := card_le_algebraRank_monoidAlgebra F (ProjectiveSpecialLinearGroups n K)
  rw [ProjectiveSpecialLinearGroups.natCard_eq n K hq] at h
  exact h

end ProjectiveSpecialLinearGroupAlgebras.R006136
