import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ProjectiveSpecialLinearGroupAlgebras
import Catalogue.RankHelpers.ProjectiveSpecialLinearGroups
import OpenTanuki.Phase1.ClassNumberBound
import Catalogue.Properties.ProjectiveSpecialLinearGroups

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of `F[PSL_(n+1)(q)]`, for `n ≥ 1` and a
finite field `K` with `q` elements, has tensor rank at least
`⌈3 (q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1))/8⌉`. The group is not abelian, so it
has at most `5/8` of its order of conjugacy classes (Gustafson's bound), and the commutator has
tensor rank at least the order `q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1)` minus the
number of classes. -/

namespace ProjectiveSpecialLinearGroupAlgebras.R006142

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `(x, y) ↦ x y - y x` of `F[PSL_(n+1)(q)]`, for `n ≥ 1` and
a finite field `K` with `q` elements, has tensor rank at least
`⌈3 (q^(n(n+1)/2) ∏_{i=1}^n (q^(i+1) - 1) / gcd(n + 1, q - 1))/8⌉`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K =
    q) (F : Type*) [Field F] :
    (3 *
      ((q ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ (i + 1) - 1)) / Nat.gcd (n + 1) (q - 1))
        + 7) / 8 ≤ bilinearRank (projectiveSpecialLinearGroupAlgebraCommutator n K F) := by
  have hc : Nat.card (ProjectiveSpecialLinearGroups n K) =
    (q ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ (i + 1) - 1)) / Nat.gcd (n + 1) (q - 1) :=
    ProjectiveSpecialLinearGroups.natCard_eq n K hq
  have h := ceil_three_eighths_card_le_bilinearRank_commutator F (ProjectiveSpecialLinearGroups n K)
    (fun h => ProjectiveSpecialLinearGroups.not_isNilpotentGroup n hn K
      (@CommGroup.isNilpotent _ _ h))
  rw [hc] at h
  exact h

end ProjectiveSpecialLinearGroupAlgebras.R006142
