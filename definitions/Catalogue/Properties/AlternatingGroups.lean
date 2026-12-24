import Catalogue.AlternatingGroups
import Catalogue.Properties.Support.SimpleGroups
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite

/-! The properties of the alternating groups `A_n` that the record O000501 asserts, mostly from
Mathlib's theorems on `alternatingGroup`.

* `A_n` has order `n!/2` for `n ≥ 2` (`natCard`).
* `A_n` is simple for `n ≥ 5` (`isSimpleGroup`) and for `n = 3` (`isSimpleGroup_three`), and is
  not simple for `n = 2` (`not_isSimpleGroup_two`) and `n = 4` (`not_isSimpleGroup_four`).
* `A_n` is abelian, cyclic, and nilpotent for `n ≤ 3` (`isCommutative`, `isCyclicGroup`,
  `isNilpotentGroup`), and none of these for `n ≥ 4` (`not_isCommutative`,
  `not_isCyclicGroup`, `not_isNilpotentGroup`), since its center is trivial.
* `A_n` is solvable for `n ≤ 4` (`isSolvableGroup`), and perfect and not solvable for `n ≥ 5`
  (`isPerfectGroup`, `not_isSolvableGroup`); it is not perfect for `n = 3, 4`
  (`not_isPerfectGroup`).

The statements for `n ≤ 3` and `n ≤ 4` also cover `n = 0, 1`, below the record's range `n ≥ 2`. -/

namespace Catalogue.AlternatingGroups

open Catalogue.Properties

/-- Let `n ≥ 2`. Then `A_n` has order `n!/2`. -/
theorem natCard {n : ℕ} (hn : 2 ≤ n) : Nat.card (AlternatingGroups n) = n.factorial / 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [nat_card_alternatingGroup, Nat.card_fin]

/-- Let `n ≥ 5`. Then `A_n` is simple. -/
theorem isSimpleGroup {n : ℕ} (hn : 5 ≤ n) : IsSimpleGroup (AlternatingGroups n) :=
  alternatingGroup.isSimpleGroup (by rwa [Nat.card_fin])

/-- Let `n ≥ 5`. Then `A_n` is perfect. -/
theorem isPerfectGroup {n : ℕ} (hn : 5 ≤ n) : IsPerfectGroup (AlternatingGroups n) :=
  ⟨commutator_alternatingGroup_eq_top (by rwa [Nat.card_fin])⟩

/-- Let `n ≥ 5`. Then `A_n` is not solvable. -/
theorem not_isSolvableGroup {n : ℕ} (hn : 5 ≤ n) : ¬ IsSolvableGroup (AlternatingGroups n) := by
  have := (isSimpleGroup hn).toNontrivial
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup (isPerfectGroup hn)

/-- Let `n ≤ 4`. Then `A_n` is solvable. -/
theorem isSolvableGroup {n : ℕ} (hn : n ≤ 4) : IsSolvableGroup (AlternatingGroups n) :=
  alternatingGroup.isSolvable (by rwa [Nat.card_fin])

/-- Let `n ≤ 3`. Then `A_n` is abelian. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 3) : IsCommutative (AlternatingGroups n) :=
  alternatingGroup.isMulCommutative_of_card_le_three (by rwa [Nat.card_fin])

/-- Let `n ≤ 3`. Then `A_n` is nilpotent. -/
theorem isNilpotentGroup {n : ℕ} (hn : n ≤ 3) : IsNilpotentGroup (AlternatingGroups n) := by
  have : IsMulCommutative (alternatingGroup (Fin n)) := isCommutative hn
  exact inferInstanceAs (Group.IsNilpotent (alternatingGroup (Fin n)))

/-- Let `n ≤ 3`. Then `A_n` is cyclic: it is trivial for `n ≤ 2` and of prime order `3` for
`n = 3`. -/
theorem isCyclicGroup {n : ℕ} (hn : n ≤ 3) : IsCyclicGroup (AlternatingGroups n) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact isCyclic_of_subsingleton
  · have h3 : n = 3 ∨ n = 2 := by omega
    rcases h3 with rfl | rfl
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact isCyclic_of_prime_card (p := 3) ((natCard (n := 3) (by norm_num)).trans (by decide))
    · have hcard : Nat.card (AlternatingGroups 2) = 1 := natCard le_rfl
      have := (Nat.card_eq_one_iff_unique.mp hcard).1
      exact isCyclic_of_subsingleton

/-- The alternating group `A_3` is simple, since it has prime order `3`. -/
theorem isSimpleGroup_three : IsSimpleGroup (AlternatingGroups 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isSimpleGroup_of_prime_card (p := 3) ((natCard (n := 3) (by norm_num)).trans (by decide))

/-- The alternating group `A_2` is not simple, since it is trivial. -/
theorem not_isSimpleGroup_two : ¬ IsSimpleGroup (AlternatingGroups 2) := by
  intro h
  have hcard : Nat.card (AlternatingGroups 2) = 1 := natCard le_rfl
  have := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact not_nontrivial _ h.toNontrivial

/-- Let `n ≥ 4`. Then `A_n` is not abelian, since its center is trivial and it is nontrivial. -/
theorem not_isCommutative {n : ℕ} (hn : 4 ≤ n) : ¬ IsCommutative (AlternatingGroups n) := by
  intro h
  have hc := alternatingGroup.center_eq_bot (α := Fin n) (by rw [Nat.card_fin]; exact hn)
  have := alternatingGroup.nontrivial_of_three_le_card (α := Fin n) (by rw [Nat.card_fin]; omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : alternatingGroup (Fin n))
  have hmem : g ∈ Subgroup.center (alternatingGroup (Fin n)) :=
    Subgroup.mem_center_iff.mpr fun x => h.is_comm.comm x g
  rw [hc, Subgroup.mem_bot] at hmem
  exact hg hmem

/-- Let `n ≥ 4`. Then `A_n` is not cyclic. -/
theorem not_isCyclicGroup {n : ℕ} (hn : 4 ≤ n) : ¬ IsCyclicGroup (AlternatingGroups n) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative hn)

/-- Let `n ≥ 4`. Then `A_n` is not nilpotent, since a nontrivial nilpotent group has a nontrivial
center while the center of `A_n` is trivial. -/
theorem not_isNilpotentGroup {n : ℕ} (hn : 4 ≤ n) : ¬ IsNilpotentGroup (AlternatingGroups n) := by
  intro h
  have := alternatingGroup.nontrivial_of_three_le_card (α := Fin n) (by rw [Nat.card_fin]; omega)
  exact @Group.IsNilpotent.center_ne_bot _ _ _ h
    (alternatingGroup.center_eq_bot (α := Fin n) (by rw [Nat.card_fin]; exact hn))

/-- The alternating group `A_4` is not simple: it is solvable and not abelian. -/
theorem not_isSimpleGroup_four : ¬ IsSimpleGroup (AlternatingGroups 4) := by
  intro h
  exact not_isCommutative le_rfl
    ⟨⟨fun a b => (IsSimpleGroup.comm_iff_isSolvable.mpr (isSolvableGroup le_rfl)) a b⟩⟩

/-- Let `3 ≤ n ≤ 4`. Then `A_n` is not perfect, since it is solvable and nontrivial. -/
theorem not_isPerfectGroup {n : ℕ} (h3 : 3 ≤ n) (h4 : n ≤ 4) :
    ¬ IsPerfectGroup (AlternatingGroups n) := by
  intro h
  have := alternatingGroup.nontrivial_of_three_le_card (α := Fin n) (by rw [Nat.card_fin]; omega)
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup h (isSolvableGroup h4)

end Catalogue.AlternatingGroups
