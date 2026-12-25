import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.AffineGeneralLinearGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.AffineGeneralLinearGroups
import OpenTanuki.Phase1.ClassNumberBound
import Catalogue.Properties.AffineGeneralLinearGroupsOverFiniteFields

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of `F[AGL_n(q)]`, for `n ≥ 2` and a finite
field `K` with `q` elements, has tensor rank at least `⌈3 (q^(n(n+1)/2) ∏_{i=1}^n (q^i - 1))/8⌉`.
The group is not abelian, so it has at most `5/8` of its order of conjugacy classes (Gustafson's
bound), and the commutator has tensor rank at least the order `q^(n(n+1)/2) ∏_{i=1}^n (q^i - 1)`
minus the number of classes. -/

namespace AffineGeneralLinearGroupAlgebrasOverFiniteFields.R006123

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `(x, y) ↦ x y - y x` of `F[AGL_n(q)]`, for `n ≥ 2` and a
finite field `K` with `q` elements, has tensor rank at least
`⌈3 (q^(n(n+1)/2) ∏_{i=1}^n (q^i - 1))/8⌉`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q)
    (F : Type*) [Field F] :
    (3 * (q ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1)) + 7) / 8 ≤
      bilinearRank (finiteAffineGeneralLinearGroupAlgebraCommutator n K F) := by
  have hc : Nat.card (AffineGeneralLinearGroupsOverFiniteFields n K) =
    q ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ i - 1) :=
    AffineGeneralLinearGroupsOverFiniteFields.natCard_eq n K hq
  have h :=
    ceil_three_eighths_card_le_bilinearRank_commutator F
      (AffineGeneralLinearGroupsOverFiniteFields n K)
    (AffineGeneralLinearGroupsOverFiniteFields.not_isCommutative n K hn)
  rw [hc] at h
  exact h

end AffineGeneralLinearGroupAlgebrasOverFiniteFields.R006123
