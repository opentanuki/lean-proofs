import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.AlternatingGroupAlgebras
import OpenTanuki.Phase1.ClassNumberBound
import Catalogue.Properties.AlternatingGroups

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of `F[A_n]`, for `n ≥ 4`, has tensor rank
at least `⌈3 (n!/2)/8⌉`. The group is not abelian, so it has at most `5/8` of its order of conjugacy
classes (Gustafson's bound), and the commutator has tensor rank at least the order `n!/2` minus the
number of classes. -/

namespace AlternatingGroupAlgebras.R006116

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `(x, y) ↦ x y - y x` of `F[A_n]`, for `n ≥ 4`, has tensor
rank at least `⌈3 (n!/2)/8⌉`. -/
theorem main (n : ℕ) (hn : 4 ≤ n) (F : Type*) [Field F] :
    (3 * (n.factorial / 2) + 7) / 8 ≤ bilinearRank (alternatingGroupAlgebraCommutator n F) := by
  have hc : Nat.card (AlternatingGroups n) = n.factorial / 2 :=
    (finrank_monoidAlgebra F (AlternatingGroups n)).symm.trans
    (finrank_eq_of_basis (AlternatingGroupAlgebras.basis n (by omega) F))
  have h := ceil_three_eighths_card_le_bilinearRank_commutator F (AlternatingGroups n)
    (AlternatingGroups.not_isCommutative hn)
  rw [hc] at h
  exact h

end AlternatingGroupAlgebras.R006116
