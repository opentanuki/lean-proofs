import Catalogue.Properties.MetacyclicFrobenius
import Catalogue.Properties.Characters.MetacyclicGroups

/-! The complex characters of the Frobenius groups `C_p ⋊ C_d` of order `pd` of record O000716, for a
prime `p` and a divisor `d` of `p - 1`. An integer `r` of multiplicative order `d` modulo `p` exists
because `𝔽_p^×` is cyclic of order `p - 1`, and the group is the metacyclic group with `m = p`,
`n = d`, `r`, and `t = 0` (`MetacyclicFrobenius.toFrob`). Multiplication by `r` fixes only the
trivial character of `ℤ/p` when `d ≥ 2`, and moves the others in orbits of size `d`, so the group has
`d` linear characters and `(p - 1)/d` characters of degree `d`, and `d + (p - 1)/d` conjugacy
classes. -/

namespace Catalogue.FrobeniusGroupsOfOrderPd

open OpenTanuki.RepresentationTheory Catalogue.Properties.MetacyclicFrobenius

variable (p : ℕ) [hp : Fact p.Prime]

/-- For a divisor `d` of `p - 1` there is an integer `r` of multiplicative order `d` modulo `p`. -/
theorem exists_orderOf_eq {d : ℕ} (hd : d ∣ p - 1) : ∃ r : ℕ, orderOf (r : ZMod p) = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hg0 : orderOf g ≠ 0 := by
    rw [hg]
    have := hp.out.two_le
    omega
  refine ⟨((g ^ ((p - 1) / d) : (ZMod p)ˣ) : ZMod p).val, ?_⟩
  rw [ZMod.natCast_zmod_val, orderOf_units, ← hg, orderOf_pow_orderOf_div hg0 (hg ▸ hd)]

variable (d r : ℕ) [NeZero d] [hr : Fact ((r : ZMod p) ^ d = 1)]

omit hr in
/-- Multiplication by an element `r` of order `d` acts freely on the nonzero residues. -/
theorem freeAction (hord : orderOf (r : ZMod p) = d) : MetacyclicGroups.FreeAction p d r := by
  intro x k hk
  by_cases hx : x = 0
  · exact Or.inr (by rw [hx, zero_mul])
  left
  have h1 : (r : ZMod p) ^ (k : ℕ) = 1 := by
    have h2 : x * (r : ZMod p) ^ (k : ℕ) = x * 1 := by rw [hk, mul_one]
    exact mul_left_cancel₀ hx h2
  have hdvd := orderOf_dvd_of_pow_eq_one h1
  rw [hord] at hdvd
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd k.isLt)

omit [NeZero d] hr in
/-- For `d ≥ 2` only the residue `0` satisfies `xr = x`. -/
theorem fixedCount_eq (hord : orderOf (r : ZMod p) = d) (hd : 2 ≤ d) :
    MetacyclicGroups.fixedCount p r = 1 := by
  rw [MetacyclicGroups.fixedCount, Fintype.card_eq_one_iff]
  refine ⟨⟨0, zero_mul _⟩, fun ⟨x, hx⟩ => Subtype.ext ?_⟩
  have hr1 : (r : ZMod p) ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    omega
  have : x * ((r : ZMod p) - 1) = 0 := by rw [mul_sub, mul_one, hx, sub_self]
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hr1)

/-- For `d = 1` every residue satisfies `xr = x`. -/
theorem fixedCount_eq_of_one (hord : orderOf (r : ZMod p) = 1) :
    MetacyclicGroups.fixedCount p r = p := by
  rw [orderOf_eq_one_iff] at hord
  rw [MetacyclicGroups.fixedCount]
  exact (Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => by rw [hord, mul_one])).trans
    (ZMod.card p)

end Catalogue.FrobeniusGroupsOfOrderPd

namespace Catalogue.FrobeniusGroupsOfOrderPd

open OpenTanuki.RepresentationTheory Catalogue.Properties.MetacyclicFrobenius

/-- Let `p` be a prime and `d ≥ 1` a divisor of `p - 1`. Then the Frobenius group `C_p ⋊ C_d` of
order `pd` has `d + (p - 1)/d` conjugacy classes, and its irreducible complex characters are `d` of
degree `1` and `(p - 1)/d` of degree `d`. -/
theorem characterData (p d : ℕ) [hp : Fact p.Prime] (hd0 : 1 ≤ d) (hd : d ∣ p - 1) :
    CharacterData (FrobeniusGroupsOfOrderPd p d) (d + (p - 1) / d)
      (Multiset.replicate d 1 + Multiset.replicate ((p - 1) / d) d) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨r, hord⟩ := exists_orderOf_eq p hd
  have : Fact ((r : ZMod p) ^ d = 1) := ⟨hord ▸ pow_orderOf_eq_one _⟩
  have h := MetacyclicGroups.characterData (m := p) (n := d) (r := r) (t := 0)
    (freeAction p d r hord)
  have e := MulEquiv.ofBijective (toFrob p d r) (toFrob_bijective p d r hord)
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · have hd1 : d = 1 := by omega
    subst hd1
    rw [fixedCount_eq_of_one p r hord] at h
    have hp1 : 1 ≤ p := hp.out.one_lt.le
    have e1 : p * 1 + (p - p) / 1 = 1 + (p - 1) / 1 := by omega
    have e2 : Multiset.replicate (p * 1) 1 + Multiset.replicate ((p - p) / 1) 1 =
        Multiset.replicate 1 1 + Multiset.replicate ((p - 1) / 1) 1 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, e1]
    rw [e1, e2] at h
    exact h.congr e
  · rw [fixedCount_eq p d r hord hd2, one_mul] at h
    exact h.congr e

end Catalogue.FrobeniusGroupsOfOrderPd
