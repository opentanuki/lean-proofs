import Catalogue.AlternatingGroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorial.Basic
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Combinatorics.Enumerative.Composition

/-! Over every field the group algebra of A_n needs at least 2|A_n| - k(A_n) products (Alder-Strassen over the algebraic closure), and k(A_n) ≤ min(|A_n|, 2^n): each conjugacy class of S_n splits into at most two classes of the index-two subgroup A_n, the classes of S_n are indexed by partitions of n, and sorting the parts embeds the partitions of n into the 2^(n-1) compositions of n. -/

namespace AlternatingGroupAlgebras.R022380
open OpenTanuki Catalogue

/-- In a subgroup `H` of index at most two, two elements of `H` that are conjugate in `G` are
conjugate in `H`, or the first conjugated by a fixed `τ ∉ H` is conjugate in `H` to the second. -/
theorem isConj_or {G : Type*} [Group G] (H : Subgroup G)
    (hH : ∀ a b : G, a ∉ H → b ∉ H → a * b⁻¹ ∈ H) (τ : G) (hτ : τ ∉ H) (h₁ h₂ : H)
    (h : IsConj (h₁ : G) (h₂ : G)) :
    IsConj h₁ h₂ ∨ IsConj (⟨τ * h₁ * τ⁻¹, by
      have : τ * h₁ ∉ H := fun hm => hτ (by simpa using H.mul_mem hm (H.inv_mem h₁.2))
      simpa [mul_assoc] using hH _ _ this hτ⟩ : H) h₂ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  by_cases hcH : c ∈ H
  · left
    refine isConj_iff.mpr ⟨⟨c, hcH⟩, Subtype.ext ?_⟩
    simpa using hc
  · right
    refine isConj_iff.mpr ⟨⟨c * τ⁻¹, hH _ _ hcH hτ⟩, Subtype.ext ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
    rw [← hc]
    group

/-- A subgroup of index at most two has at most twice as many conjugacy classes. -/
theorem card_conjClasses_le {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hH : ∀ a b : G, a ∉ H → b ∉ H → a * b⁻¹ ∈ H) :
    Nat.card (ConjClasses H) ≤ 2 * Nat.card (ConjClasses G) := by
  classical
  let φ : ConjClasses H → ConjClasses G := ConjClasses.map H.subtype
  by_cases hall : ∀ g : G, g ∈ H
  · have hinj : Function.Injective φ := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
      obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective y
      have h : IsConj (a : G) (b : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hxy
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff.mpr ⟨⟨c, hall c⟩, Subtype.ext (by simpa using hc)⟩)
    have := Nat.card_le_card_of_injective φ hinj
    omega
  · push Not at hall
    obtain ⟨τ, hτ⟩ := hall
    let s : ConjClasses G → ConjClasses H := Function.invFun φ
    let ψ : ConjClasses H → ConjClasses G × Bool := fun x => (φ x, decide (x = s (φ x)))
    have key : ∀ x y : ConjClasses H, φ x = φ y → x ≠ y → x = s (φ x) ∨ y = s (φ y) := by
      intro x y hxy hne
      by_contra hc
      push Not at hc
      obtain ⟨hx, hy⟩ := hc
      obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
      obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective y
      have hs : φ (s (φ (ConjClasses.mk a))) = φ (ConjClasses.mk a) :=
        Function.invFun_eq ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := ConjClasses.mk_surjective (s (φ (ConjClasses.mk a)))
      rw [← hc] at hs hx
      rw [← hxy, ← hc] at hy
      have ha : IsConj (c : G) (a : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hs
      have hb : IsConj (c : G) (b : G) := ConjClasses.mk_eq_mk_iff_isConj.mp (hs.trans hxy)
      rcases isConj_or H hH τ hτ c a ha with h1 | h1
      · exact hx (ConjClasses.mk_eq_mk_iff_isConj.mpr h1).symm
      rcases isConj_or H hH τ hτ c b hb with h2 | h2
      · exact hy (ConjClasses.mk_eq_mk_iff_isConj.mpr h2).symm
      exact hne (ConjClasses.mk_eq_mk_iff_isConj.mpr (h1.symm.trans h2))
    have hinj : Function.Injective ψ := by
      intro x y hxy
      simp only [ψ, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      by_contra hne
      have hxy : x = s (φ x) → y = s (φ y) → x = y := fun hx hy =>
        hx.trans ((congrArg s h1).trans hy.symm)
      rcases key x y h1 hne with hx | hy
      · have hy : y = s (φ y) := of_decide_eq_true (h2 ▸ decide_eq_true hx)
        exact hne (hxy hx hy)
      · have hx : x = s (φ x) := of_decide_eq_true (h2.symm ▸ decide_eq_true hy)
        exact hne (hxy hx hy)
    have := Nat.card_le_card_of_injective ψ hinj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
    omega

/-- Sorting the parts of a partition gives a composition. -/
def toComp {n : ℕ} (p : Nat.Partition n) : Composition n where
  blocks := Multiset.sort p.parts
  blocks_pos hi := p.parts_pos (by simpa using hi)
  blocks_sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]; exact p.parts_sum

theorem card_partition_le (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2 ^ (n - 1) := by
  rw [← composition_card]
  refine Fintype.card_le_of_injective toComp fun p q h => ?_
  have hb : Multiset.sort p.parts = Multiset.sort q.parts :=
    congrArg Composition.blocks h
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq (s := p.parts) (r := fun a b => a ≤ b),
    ← Multiset.sort_eq (s := q.parts) (r := fun a b => a ≤ b), hb]

/-- The symmetric group `S_n` has at most as many conjugacy classes as `n` has partitions. -/
theorem card_conjClasses_perm_le (n : ℕ) :
    Nat.card (ConjClasses (Equiv.Perm (Fin n))) ≤ Fintype.card (Nat.Partition n) := by
  classical
  let f : ConjClasses (Equiv.Perm (Fin n)) → (Fintype.card (Fin n)).Partition :=
    Quotient.lift (fun σ => σ.partition) (fun _ _ h => Equiv.Perm.partition_eq_of_isConj.mp h)
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨τ, rfl⟩ := ConjClasses.mk_surjective b
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr hab)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := Nat.Partition _)] at h
  simpa only [Fintype.card_fin] using h

/-- `A_n` has at most `2^n` conjugacy classes. -/
theorem card_conjClasses_alt_le (n : ℕ) :
    Nat.card (ConjClasses (alternatingGroup (Fin n))) ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := Nat.card_le_card_of_surjective _ (ConjClasses.mk_surjective (α := alternatingGroup (Fin 0)))
    have h1 : Nat.card (alternatingGroup (Fin 0)) = 1 := by
      rw [Nat.card_eq_fintype_card]; rfl
    simp only [pow_zero]
    omega
  have hH : ∀ a b : Equiv.Perm (Fin n), a ∉ alternatingGroup (Fin n) →
      b ∉ alternatingGroup (Fin n) → a * b⁻¹ ∈ alternatingGroup (Fin n) := by
    intro a b ha hb
    rw [Equiv.Perm.mem_alternatingGroup] at ha hb ⊢
    rw [map_mul, map_inv, (Int.units_eq_one_or _).resolve_left ha,
      (Int.units_eq_one_or _).resolve_left hb]
    rfl
  have h1 := card_conjClasses_le (alternatingGroup (Fin n)) hH
  have h2 := card_conjClasses_perm_le n
  have h3 := card_partition_le n
  have h4 : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ']; congr 1; omega
  omega

/-- The value `n! - min(2^n, n!/2)` is at most `2 |A_n| - k(A_n)`. -/
theorem value_le (n : ℕ) (r : ℕ)
    (hb : 2 * Nat.card (alternatingGroup (Fin n)) - Nat.card (ConjClasses (alternatingGroup (Fin n))) ≤ r) :
    (((Nat.factorial n : ℕ) : ℚ) - (min ((2 : ℚ) ^ n) (((Nat.factorial n : ℕ) : ℚ) / (2 : ℚ)))) ≤
      (r : ℚ) := by
  have hk1 : Nat.card (ConjClasses (alternatingGroup (Fin n))) ≤ Nat.card (alternatingGroup (Fin n)) :=
    Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective
  have hk2 := card_conjClasses_alt_le n
  have hN : 1 ≤ Nat.card (alternatingGroup (Fin n)) := Nat.card_pos
  rcases lt_or_ge n 2 with hn | hn
  · have hf : n.factorial = 1 := by interval_cases n <;> rfl
    rw [hf]
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ n := one_le_pow₀ (by norm_num)
    rw [min_eq_right (by push_cast; linarith)]
    have : 1 ≤ r := by omega
    have : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast this
    push_cast
    linarith
  · have hc : Nat.card (alternatingGroup (Fin n)) = n.factorial / 2 := by
      rw [Nat.card_eq_fintype_card]
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      rw [card_alternatingGroup, Fintype.card_fin]
    have hd : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn
    have hN2 : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
      rw [hc]; exact Nat.mul_div_cancel' hd
    have hb' : ((2 * Nat.card (alternatingGroup (Fin n)) -
        Nat.card (ConjClasses (alternatingGroup (Fin n))) : ℕ) : ℚ) ≤ (r : ℚ) := by
      exact_mod_cast hb
    rw [Nat.cast_sub (by omega)] at hb'
    push_cast at hb'
    have hk1' : (Nat.card (ConjClasses (alternatingGroup (Fin n))) : ℚ) ≤
        (Nat.card (alternatingGroup (Fin n)) : ℚ) := by exact_mod_cast hk1
    have hk2' : (Nat.card (ConjClasses (alternatingGroup (Fin n))) : ℚ) ≤ (2 : ℚ) ^ n := by
      exact_mod_cast hk2
    have hNq : ((n.factorial : ℕ) : ℚ) = 2 * (Nat.card (alternatingGroup (Fin n)) : ℚ) := by
      rw [← hN2]; push_cast; ring
    rw [hNq]
    have hmin : (Nat.card (ConjClasses (alternatingGroup (Fin n))) : ℚ) ≤
        min ((2 : ℚ) ^ n) (2 * (Nat.card (alternatingGroup (Fin n)) : ℚ) / 2) :=
      le_min hk2' (by linarith)
    linarith

theorem main (n : ℕ) (R : Type) [Field R] :
    (((Nat.factorial n : ℕ) : ℚ) - (min ((2 : ℚ) ^ n) (((Nat.factorial n : ℕ) : ℚ) / (2 : ℚ)))) ≤ ((OpenTanuki.bilinearRank (Catalogue.alternatingGroupAlgebraMultiplication n R) : ℕ) : ℚ) := by
  refine value_le n _ ?_
  exact (two_mul_card_sub_le_quadraticComplexity_monoidAlgebra R (alternatingGroup (Fin n))).trans
    (quadraticComplexity_bilinearPolynomials_le_bilinearRank _)

end AlternatingGroupAlgebras.R022380