import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.MetacyclicGroupAlgebras
import OpenTanuki.Phase1.ClassNumberBound
import Catalogue.Properties.MetacyclicGroups

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of `F[G]`, for `n ≥ 2` and
`r ≢ 1 (mod m)`, has tensor rank at least `⌈3 (m n)/8⌉`. The group is not abelian, so it has at most
`5/8` of its order of conjugacy classes (Gustafson's bound), and the commutator has tensor rank at
least the order `m n` minus the number of classes. -/

namespace MetacyclicGroupAlgebras.R006117

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `(x, y) ↦ x y - y x` of `F[G]`, for `n ≥ 2` and
`r ≢ 1 (mod m)`, has tensor rank at least `⌈3 (m n)/8⌉`. -/
theorem main (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) *
    r = t)] (hn2 : 2 ≤ n) (hr : (r : ZMod m) ≠ 1) (F : Type*) [Field F] :
    (3 * (m * n) + 7) / 8 ≤ bilinearRank (metacyclicGroupAlgebraCommutator m n r t F) := by
  have hc : Nat.card (MetacyclicGroups m n r t) = m * n :=
    (finrank_monoidAlgebra F (MetacyclicGroups m n r t)).symm.trans
    (finrank_eq_of_basis (MetacyclicGroupAlgebras.basis m n r t F))
  have h := ceil_three_eighths_card_le_bilinearRank_commutator F (MetacyclicGroups m n r t)
    (fun h => hr (MetacyclicGroups.r_eq_one_of_isCommutative m n r t hn2 h))
  rw [hc] at h
  exact h

end MetacyclicGroupAlgebras.R006117
