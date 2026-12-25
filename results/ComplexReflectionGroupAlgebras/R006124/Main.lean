import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ComplexReflectionGroupAlgebras
import Catalogue.RankHelpers.ComplexReflectionGroups
import OpenTanuki.Phase1.ClassNumberBound
import Catalogue.Properties.ComplexReflectionGroups

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of `F[G(m, p, n)]`, for `p ∣ m` and
`n ≥ 3`, has tensor rank at least `⌈3 (m^n n!/p)/8⌉`. The group is not abelian, so it has at most
`5/8` of its order of conjugacy classes (Gustafson's bound), and the commutator has tensor rank at
least the order `m^n n!/p` minus the number of classes. -/

namespace ComplexReflectionGroupAlgebras.R006124

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `(x, y) ↦ x y - y x` of `F[G(m, p, n)]`, for `p ∣ m` and
`n ≥ 3`, has tensor rank at least `⌈3 (m^n n!/p)/8⌉`. -/
theorem main (m p n : ℕ) [NeZero m] [Fact (p ∣ m)] (hn : 3 ≤ n) (F : Type*) [Field F] :
    (3 * (m ^ n * n.factorial / p) + 7) / 8 ≤
      bilinearRank (complexReflectionGroupAlgebraCommutator m p n F) := by
  have hc : Nat.card (ComplexReflectionGroups m p n) = m ^ n * n.factorial / p :=
    ComplexReflectionGroups.natCard_eq m p n (by omega)
  have h := ceil_three_eighths_card_le_bilinearRank_commutator F (ComplexReflectionGroups m p n)
    (ComplexReflectionGroups.not_isCommutative m p n hn)
  rw [hc] at h
  exact h

end ComplexReflectionGroupAlgebras.R006124
