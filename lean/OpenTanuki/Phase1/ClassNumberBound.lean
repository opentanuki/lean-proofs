import OpenTanuki.Standard.MonoidAlgebraBounds
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! A bound on the number `k(G)` of conjugacy classes of a finite nonabelian group `G`, and the
lower bound on the tensor rank of the commutator of its group algebra that follows from it.

Let `Z` be the center of `G`. The classes of the central elements are the `|Z|` singletons, and
every other class has at least two elements, so the class equation gives `2 k(G) ≤ |G| + |Z|`.
For a nonabelian group the quotient `G/Z` is not cyclic, so its order, the index of `Z`, is
neither `1` nor a prime, and `4 |Z| ≤ |G|`. Together, `8 k(G) ≤ 5 |G|`, which is Gustafson's
bound: the commuting probability `k(G)/|G|` of a nonabelian group is at most `5/8`. The
commutator `(x, y) ↦ xy - yx` of `F[G]` has tensor rank at least `|G| - k(G)`, hence at least
`3 |G|/8`. -/

namespace OpenTanuki

open ConjClasses

/-- Let `G` be a finite group with center `Z`. Then `2 k(G) ≤ |G| + |Z|`, because the classes of
the central elements are singletons and all other conjugacy classes have at least two
elements. -/
theorem two_mul_card_conjClasses_le (G : Type*) [Group G] [Finite G] :
    2 * Nat.card (ConjClasses G) ≤ Nat.card G + Nat.card (Subgroup.center G) := by
  classical
  cases nonempty_fintype G
  have hce := Group.card_center_add_sum_card_noncenter_eq_card G
  have hZ : Fintype.card (Subgroup.center G) = Fintype.card ((noncenter G)ᶜ : Set _) :=
    Fintype.card_congr ((mk_bijOn G).equiv _)
  rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl] at hZ
  have hle : (noncenter G).toFinset.card ≤ Fintype.card (ConjClasses G) := Finset.card_le_univ _
  have hS : (noncenter G).toFinset.card • 2 ≤
      ∑ x ∈ (noncenter G).toFinset, x.carrier.toFinset.card := by
    apply Finset.card_nsmul_le_sum
    intro x hx
    rw [Set.mem_toFinset, mem_noncenter] at hx
    exact Finset.one_lt_card_iff_nontrivial.mpr (by rwa [← Finset.nontrivial_coe, Set.coe_toFinset])
  rw [smul_eq_mul] at hS
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- Let `G` be a finite nonabelian group with center `Z`. Then `4 |Z| ≤ |G|`: the index of `Z` is
not `1`, and it is not a prime, since a quotient by the center is never a nontrivial cyclic group
of a nonabelian group. -/
theorem four_mul_card_center_le (G : Type*) [Group G] [Finite G] (h : ¬ IsMulCommutative G) :
    4 * Nat.card (Subgroup.center G) ≤ Nat.card G := by
  have hmul := Subgroup.card_mul_index (Subgroup.center G)
  have hcyc : ¬ IsCyclic (G ⧸ Subgroup.center G) := fun hc =>
    h ((QuotientGroup.mk' (Subgroup.center G)).isMulCommutative_of_isCyclic_of_ker_le_center
      (by rw [QuotientGroup.ker_mk']))
  have hidx : 4 ≤ (Subgroup.center G).index := by
    have h0 : (Subgroup.center G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : (Subgroup.center G).index ≠ 1 := fun h1 => by
      rw [Subgroup.index_eq_one] at h1
      exact h ⟨⟨fun a b => (Subgroup.mem_center_iff.mp (h1 ▸ Subgroup.mem_top b) a)⟩⟩
    have hp : ∀ p : ℕ, p.Prime → (Subgroup.center G).index ≠ p := fun p hp hidx => by
      have : Fact p.Prime := ⟨hp⟩
      exact hcyc (isCyclic_of_prime_card (p := p) (hidx ▸ rfl))
    have h2 := hp 2 Nat.prime_two
    have h3 := hp 3 Nat.prime_three
    omega
  calc 4 * Nat.card (Subgroup.center G)
        ≤ (Subgroup.center G).index * Nat.card (Subgroup.center G) := Nat.mul_le_mul_right _ hidx
    _ = Nat.card G := by rw [mul_comm, hmul]

/-- Gustafson's bound: a finite nonabelian group `G` has at most `5 |G|/8` conjugacy classes, so
that `3 |G| ≤ 8 (|G| - k(G))`. -/
theorem three_mul_card_le_eight_mul_card_sub (G : Type*) [Group G] [Finite G]
    (h : ¬ IsMulCommutative G) :
    3 * Nat.card G ≤ 8 * (Nat.card G - Nat.card (ConjClasses G)) := by
  have h1 := two_mul_card_conjClasses_le G
  have h2 := four_mul_card_center_le G h
  omega

/-- Let `G` be a finite nonabelian group and `F` a field. Then the commutator `(x, y) ↦ xy - yx` of
the group algebra `F[G]` has tensor rank at least `⌈3 |G|/8⌉`. -/
theorem ceil_three_eighths_card_le_bilinearRank_commutator (F : Type*) [Field F] (G : Type*)
    [Group G] [Finite G] (h : ¬ IsMulCommutative G) :
    (3 * Nat.card G + 7) / 8 ≤
      bilinearRank (LinearMap.mul F (MonoidAlgebra F G) -
        (LinearMap.mul F (MonoidAlgebra F G)).flip) := by
  have h1 := card_sub_card_conjClasses_le_bilinearRank_commutator F G
  have h2 := three_mul_card_le_eight_mul_card_sub G h
  omega

end OpenTanuki
