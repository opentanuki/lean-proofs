import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ExtraspecialGroupAlgebras
import Catalogue.Properties.Characters.HeisenbergGroups

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of `F[G]`, for the extraspecial group `G`
of order `p^(2n+1)` and either sign, for a prime `p`, has tensor rank at least
`(p - 1)(p^(2n) - 1)`. The kernel of `x ↦ [x, ·]` is the center of the group algebra, whose
dimension is the number `p^(2n) + p - 1` of conjugacy classes of the group, so the commutator has
tensor rank at least `p^(2n+1) - (p^(2n) + p - 1) = (p - 1)(p^(2n) - 1)`. -/

namespace ExtraspecialGroupAlgebras.R006091

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `(x, y) ↦ x y - y x` of `F[G]`, for a prime `p`, has tensor
rank at least `(p - 1)(p^(2n) - 1)`. -/
theorem main (p n : ℕ) (minus : Bool) [Fact p.Prime] [NeZero p] (F : Type*) [Field F] :
    (p - 1) * (p ^ (2 * n) - 1) ≤ bilinearRank (extraspecialPGroupAlgebraCommutator p n minus F) :=
      by
  have hc : Nat.card (ExtraspecialGroups p n minus) = p ^ (2 * n + 1) :=
    (finrank_monoidAlgebra F (ExtraspecialGroups p n minus)).symm.trans
      (finrank_eq_of_basis (ExtraspecialGroupAlgebras.basis p n minus F))
  have h := card_sub_card_conjClasses_le_bilinearRank_commutator F (ExtraspecialGroups p n minus)
  have hp := (Fact.out : p.Prime).one_lt
  rw [hc, (ExtraspecialGroups.characterData p n minus).card_conjClasses] at h
  have he : p ^ (2 * n + 1) - (p ^ (2 * n) + p - 1) = (p - 1) * (p ^ (2 * n) - 1) := by
    have hx := Nat.one_le_pow (2 * n) p (by omega)
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, (a + 1) ^ (2 * n) = b + 1 := ⟨(a + 1) ^ (2 * n) - 1, by omega⟩
    rw [pow_succ, hb, Nat.add_sub_cancel, Nat.add_sub_cancel,
      show (b + 1) * (a + 1) = a * b + (b + 1 + a) by ring]
    omega
  rw [he] at h
  exact h

end ExtraspecialGroupAlgebras.R006091
