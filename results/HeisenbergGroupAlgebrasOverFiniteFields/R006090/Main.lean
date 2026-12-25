import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.HeisenbergGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.HeisenbergGroups
import Catalogue.Properties.Characters.HeisenbergGroups

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of `F[H]`, for a finite field `K` with `q`
elements, has tensor rank at least `(q - 1)(q^(2n) - 1)`. The kernel of `x ↦ [x, ·]` is the center
of the group algebra, whose dimension is the number `q^(2n) + q - 1` of conjugacy classes of the
group, so the commutator has tensor rank at least
`q^(2n+1) - (q^(2n) + q - 1) = (q - 1)(q^(2n) - 1)`. -/

namespace HeisenbergGroupAlgebrasOverFiniteFields.R006090

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `(x, y) ↦ x y - y x` of `F[H]`, for a finite field `K` with
`q` elements, has tensor rank at least `(q - 1)(q^(2n) - 1)`. -/
theorem main (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (F : Type*)
    [Field F] :
    (q - 1) * (q ^ (2 * n) - 1) ≤ bilinearRank (finiteHeisenbergGroupAlgebraCommutator n K F) := by
  classical
  have h := card_sub_card_conjClasses_le_bilinearRank_commutator F
    (HeisenbergGroupsOverFiniteFields n K)
  have hq1 : 1 ≤ q := by
    have := Fintype.card_pos (α := K)
    omega
  rw [HeisenbergGroupsOverFiniteFields.natCard_eq n K hq,
    (HeisenbergGroupsOverFiniteFields.characterData n K).card_conjClasses, hq] at h
  have he : q ^ (2 * n + 1) - (q ^ (2 * n) + q - 1) = (q - 1) * (q ^ (2 * n) - 1) := by
    have hx := Nat.one_le_pow (2 * n) q hq1
    obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, (a + 1) ^ (2 * n) = b + 1 := ⟨(a + 1) ^ (2 * n) - 1, by omega⟩
    rw [pow_succ, hb, Nat.add_sub_cancel, Nat.add_sub_cancel,
      show (b + 1) * (a + 1) = a * b + (b + 1 + a) by ring]
    omega
  rw [he] at h
  exact h

end HeisenbergGroupAlgebrasOverFiniteFields.R006090
