import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.UnitriangularGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.UnitriangularGroups
import OpenTanuki.Phase1.ClassNumberBound
import Catalogue.Properties.UnitriangularGroupsOverFiniteFields

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of `F[UT_n(q)]`, for `n ≥ 3` and a finite
field `K` with `q` elements, has tensor rank at least `⌈3 (q^(n(n-1)/2))/8⌉`. The group is not
abelian, so it has at most `5/8` of its order of conjugacy classes (Gustafson's bound), and the
commutator has tensor rank at least the order `q^(n(n-1)/2)` minus the number of classes. -/

namespace UnitriangularGroupAlgebrasOverFiniteFields.R006118

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `(x, y) ↦ x y - y x` of `F[UT_n(q)]`, for `n ≥ 3` and a
finite field `K` with `q` elements, has tensor rank at least `⌈3 (q^(n(n-1)/2))/8⌉`. -/
theorem main (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q)
    (F : Type*) [Field F] :
    (3 * (q ^ (n * (n - 1) / 2)) + 7) / 8 ≤
      bilinearRank (finiteUnitriangularGroupAlgebraCommutator n K F) := by
  have hc : Nat.card (UnitriangularGroupsOverFiniteFields n K) = q ^ (n * (n - 1) / 2) :=
    UnitriangularGroupsOverFiniteFields.natCard_eq n K hq
  have h :=
    ceil_three_eighths_card_le_bilinearRank_commutator F (UnitriangularGroupsOverFiniteFields n K)
    (UnitriangularGroupsOverFiniteFields.not_isCommutative n K hn)
  rw [hc] at h
  exact h

end UnitriangularGroupAlgebrasOverFiniteFields.R006118
