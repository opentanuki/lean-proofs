import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.BorelSubgroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.BorelSubgroups
import OpenTanuki.Phase1.ClassNumberBound
import Catalogue.Properties.BorelSubgroupsOverFiniteFields

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of `F[B_n(q)]`, for `n ≥ 3` and a finite
field `K` with `q` elements, has tensor rank at least `⌈3 ((q - 1)^n q^(n(n-1)/2))/8⌉`. The group is
not abelian, so it has at most `5/8` of its order of conjugacy classes (Gustafson's bound), and the
commutator has tensor rank at least the order `(q - 1)^n q^(n(n-1)/2)` minus the number of classes.
-/

namespace BorelSubgroupAlgebrasOverFiniteFields.R006122

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `(x, y) ↦ x y - y x` of `F[B_n(q)]`, for `n ≥ 3` and a
finite field `K` with `q` elements, has tensor rank at least `⌈3 ((q - 1)^n q^(n(n-1)/2))/8⌉`. -/
theorem main (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q)
    (F : Type*) [Field F] :
    (3 * ((q - 1) ^ n * q ^ (n * (n - 1) / 2)) + 7) / 8 ≤
      bilinearRank (finiteBorelGroupAlgebraCommutator n K F) := by
  have hc : Nat.card (BorelSubgroupsOverFiniteFields n K) = (q - 1) ^ n * q ^ (n * (n - 1) / 2) :=
    BorelSubgroupsOverFiniteFields.natCard_eq n K hq
  have h :=
    ceil_three_eighths_card_le_bilinearRank_commutator F (BorelSubgroupsOverFiniteFields n K)
    (BorelSubgroupsOverFiniteFields.not_isCommutative n K hn)
  rw [hc] at h
  exact h

end BorelSubgroupAlgebrasOverFiniteFields.R006122
