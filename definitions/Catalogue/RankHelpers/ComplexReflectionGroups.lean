import Catalogue.ComplexReflectionGroups
import Mathlib.GroupTheory.Index

/-! The order of the complex reflection group `G(m, p, n)` for `n ≥ 1`. The exponent sum
`(a; σ) ↦ a_1 + ⋯ + a_n` is a homomorphism from the wreath product `C_m ≀ S_n`, of order
`m^n n!`, onto `ℤ/p`, and `G(m, p, n)` is its kernel, so `|G(m, p, n)| = m^n n!/p`. -/

namespace Catalogue.ComplexReflectionGroups

/-- For `p ∣ m`, the exponent sum of a product in `C_m ≀ S_n` is the sum of the exponent sums, since
the permutation of the second factor only reorders its exponents. -/
theorem exponentSum_mul (m p n : ℕ) [NeZero m] (hp : p ∣ m)
    (v w : WreathProduct (CyclicGroups m) n) :
    exponentSum m p n (v * w) = exponentSum m p n v + exponentSum m p n w := by
  simp only [exponentSum, SemidirectProduct.mul_left, Pi.mul_apply, arrow_apply, toAdd_mul,
    Fin.val_add, cast_mod hp, Nat.cast_add, Finset.sum_add_distrib]
  rw [Equiv.sum_comp (v.right⁻¹)
    (fun i => (((Multiplicative.toAdd (w.left i)) : Fin m) : ℕ) : _ → ZMod p)]

/-- For `p ∣ m`, the exponent sum as a homomorphism from `C_m ≀ S_n` to `ℤ/p`, written
multiplicatively. -/
def exponentSumHom (m p n : ℕ) [NeZero m] (hp : p ∣ m) :
    WreathProduct (CyclicGroups m) n →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun w => Multiplicative.ofAdd (exponentSum m p n w)) fun v w => by
    rw [exponentSum_mul m p n hp, ofAdd_add]

/-- The group `G(m, p, n)` is the kernel of the exponent sum. -/
theorem subgroup_eq_ker (m p n : ℕ) [NeZero m] [hp : Fact (p ∣ m)] :
    subgroup m p n = (exponentSumHom m p n hp.out).ker := by
  ext w
  simp only [MonoidHom.mem_ker, exponentSumHom, MonoidHom.mk'_apply, ofAdd_eq_one]
  rfl

/-- For `n ≥ 1` and `p ∣ m`, the exponent sum takes every value in `ℤ/p`: the exponents
`(k, 0, …, 0)` with the identity permutation have the sum `k`. -/
theorem exponentSumHom_surjective (m p n : ℕ) [NeZero m] (hp : p ∣ m) (hn : 1 ≤ n) :
    Function.Surjective (exponentSumHom m p n hp) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact NeZero.ne m (Nat.eq_zero_of_zero_dvd hp)
  have : NeZero p := ⟨hp0⟩
  intro k
  have hlt : (Multiplicative.toAdd k).val < m :=
    lt_of_lt_of_le (ZMod.val_lt _) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hp)
  refine ⟨⟨fun i => if i = ⟨0, hn⟩ then Multiplicative.ofAdd ⟨_, hlt⟩ else 1, 1⟩, ?_⟩
  simp only [exponentSumHom, MonoidHom.mk'_apply, exponentSum]
  rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- Let `m ≥ 1`, `p ∣ m`, and `n ≥ 1`. Then the complex reflection group `G(m, p, n)` has
`m^n n!/p` elements. -/
theorem natCard_eq (m p n : ℕ) [NeZero m] [hp : Fact (p ∣ m)] (hn : 1 ≤ n) :
    Nat.card (ComplexReflectionGroups m p n) = m ^ n * n.factorial / p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact NeZero.ne m (Nat.eq_zero_of_zero_dvd hp.out)
  have : NeZero p := ⟨hp0⟩
  have hW : Nat.card (WreathProduct (CyclicGroups m) n) = m ^ n * n.factorial := by
    rw [Nat.card_congr (WreathProductGroupAlgebras.order (CyclicGroups m) n Multiplicative.toAdd),
      Nat.card_fin]
  have hidx : (subgroup m p n).index = p := by
    rw [subgroup_eq_ker, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (exponentSumHom_surjective m p n hp.out hn), Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have h := Subgroup.card_mul_index (subgroup m p n)
  rw [hidx, hW] at h
  exact Nat.eq_div_of_mul_eq_left hp0 h

end Catalogue.ComplexReflectionGroups
