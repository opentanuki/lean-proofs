import Catalogue.SymmetricGroups
import Catalogue.Properties.Support.GroupFamilies
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! The properties of the symmetric groups `S_n` that the record O000717 asserts: `S_n` is abelian,
cyclic, and nilpotent exactly when `n ≤ 2`, supersolvable exactly when `n ≤ 3`, solvable exactly
when `n ≤ 4`, simple exactly when `n = 2`, and perfect exactly when `n = 1`. In Lean `S_n` is
Mathlib's `Equiv.Perm (Fin n)`. The sign is a homomorphism onto `{±1}` whose kernel is the
alternating group; the group `S_m` embeds into `S_n` for `m ≤ n`, so the failures of nilpotency for
`S_3` and of supersolvability for `S_4`, which are checked by computation, pass to every larger
`n`. -/

namespace Catalogue.SymmetricGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies Equiv

variable (n : ℕ)

/-- The group `S_n` has order `n!`. -/
theorem natCard : Nat.card (SymmetricGroups n) = n.factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- The group `ℤ^× = {±1}` is commutative. -/
theorem units_int_comm (a b : ℤˣ) : a * b = b * a := mul_comm a b

/-- Let `n ≥ 2`. Then the transposition `(1 2)` has sign `-1`. -/
theorem sign_swap01 (hn : 2 ≤ n) :
    Perm.sign (swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) ≠ 1 := by
  rw [Perm.sign_swap (by simp [Fin.ext_iff])]
  decide

/-- Let `n ≥ 3`. Then the transpositions `(1 2)` and `(2 3)` do not commute. -/
theorem swap_mul_ne (hn : 3 ≤ n) :
    swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ * swap ⟨1, by omega⟩ ⟨2, by omega⟩ ≠
      swap ⟨1, by omega⟩ ⟨2, by omega⟩ * swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  intro h
  have := congrArg (fun σ : Perm (Fin n) => σ ⟨0, by omega⟩) h
  simp [Perm.mul_apply, swap_apply_of_ne_of_ne, Fin.ext_iff] at this

/-- Let `1 ≤ n ≤ 2`. Then `S_n` is abelian. -/
theorem isCommutative (hn1 : 1 ≤ n) (hn : n ≤ 2) : IsCommutative (SymmetricGroups n) := by
  interval_cases n
  · exact isCommutative_of_comm fun _ _ => Subsingleton.elim _ _
  · exact isCommutative_of_comm (by decide)

/-- Let `n ≥ 3`. Then `S_n` is not abelian. -/
theorem not_isCommutative (hn : 3 ≤ n) : ¬ IsCommutative (SymmetricGroups n) :=
  not_isCommutative_of_mul_ne (swap_mul_ne n hn)

/-- Let `1 ≤ n ≤ 2`. Then `S_n` is cyclic. -/
theorem isCyclicGroup (hn1 : 1 ≤ n) (hn : n ≤ 2) : IsCyclicGroup (SymmetricGroups n) := by
  interval_cases n
  · exact isCyclic_of_subsingleton
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card (p := 2) (by rw [natCard]; rfl)

/-- Let `n ≥ 3`. Then `S_n` is not cyclic. -/
theorem not_isCyclicGroup (hn : 3 ≤ n) : ¬ IsCyclicGroup (SymmetricGroups n) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative n hn)

/-- Let `1 ≤ n ≤ 2`. Then `S_n` is nilpotent. -/
theorem isNilpotentGroup (hn1 : 1 ≤ n) (hn : n ≤ 2) : IsNilpotentGroup (SymmetricGroups n) :=
  isNilpotentGroup_of_comm (IsCommutative.comm (isCommutative n hn1 hn))

/-- The group `S_3` is not nilpotent: for the `3`-cycle `c ≔ (1 2)(2 3)` and the transposition
`s ≔ (1 2)`, the iterated commutators `[c, s, …, s]` alternate between `c^2` and `c`, checked by
computation. -/
theorem not_isNilpotentGroup_three : ¬ IsNilpotentGroup (SymmetricGroups 3) :=
  not_isNilpotentGroup_of_iterComm_periodic (g := swap 0 1 * swap 1 2) (h := swap 0 1) (m := 2)
    two_pos (by decide) (by decide)

/-- Let `n ≥ 3`. Then `S_n` is not nilpotent, since it contains `S_3`. -/
theorem not_isNilpotentGroup (hn : 3 ≤ n) : ¬ IsNilpotentGroup (SymmetricGroups n) := fun h =>
  not_isNilpotentGroup_three (IsNilpotentGroup.of_injective (embedPerm hn) (embedPerm_injective hn) h)

/-- The group `S_4` is not supersolvable: every permutation `g ≠ 1` has a conjugate that is not a
power of `g`, checked by computation, so `S_4` has no nontrivial cyclic normal subgroup. -/
theorem not_isSupersolvableGroup_four : ¬ IsSupersolvableGroup (SymmetricGroups 4) :=
  not_isSupersolvableGroup_of_forall (by decide +kernel)

/-- Let `n ≥ 4`. Then `S_n` is not supersolvable, since it contains `S_4`. -/
theorem not_isSupersolvableGroup (hn : 4 ≤ n) : ¬ IsSupersolvableGroup (SymmetricGroups n) := fun h =>
  not_isSupersolvableGroup_four
    (IsSupersolvableGroup.of_injective (embedPerm hn) (embedPerm_injective hn) h)

/-- Let `1 ≤ n ≤ 3`. Then `S_n` is supersolvable: `S_1` and `S_2` are cyclic, and `S_3` has the cyclic
normal subgroup `A_3` of order three with the cyclic quotient `{±1}`. -/
theorem isSupersolvableGroup (hn1 : 1 ≤ n) (hn : n ≤ 3) : IsSupersolvableGroup (SymmetricGroups n) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · have : IsCyclic (SymmetricGroups n) := isCyclicGroup n hn1 (by omega)
    exact isSupersolvableGroup_of_isCyclic
  · obtain rfl : n = 3 := by omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3 : Nat.card (Perm.sign : Perm (Fin 3) →* ℤˣ).ker = 3 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have : IsCyclic (Perm.sign : Perm (Fin 3) →* ℤˣ).ker := isCyclic_of_prime_card h3
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic ℤˣ := isCyclic_of_prime_card (p := 2) (by rw [Nat.card_eq_fintype_card]; rfl)
    have : IsCyclic (SymmetricGroups 3 ⧸ (Perm.sign : Perm (Fin 3) →* ℤˣ).ker) :=
      isCyclic_quotient_ker _
    exact isSupersolvableGroup_of_cyclic_normal_cyclic_quotient (Perm.sign : Perm (Fin 3) →* ℤˣ).ker

/-- Let `1 ≤ n ≤ 4`. Then `S_n` is solvable: the alternating group `A_n` is solvable and the quotient
`{±1}` is abelian. -/
theorem isSolvableGroup (_hn1 : 1 ≤ n) (hn : n ≤ 4) : IsSolvableGroup (SymmetricGroups n) :=
  Perm.isSolvable (by rwa [Nat.card_fin])

/-- Let `n ≥ 5`. Then `S_n` is not solvable. -/
theorem not_isSolvableGroup (hn : 5 ≤ n) : ¬ IsSolvableGroup (SymmetricGroups n) :=
  Perm.not_isSolvable (Fin n) (by
    rw [Cardinal.mk_fin]; exact_mod_cast hn)

/-- The group `S_2` of order two is simple. -/
theorem isSimpleGroup_two : IsSimpleGroup (SymmetricGroups 2) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isSimpleGroup_of_prime_card (p := 2) (by rw [natCard]; rfl)

/-- The trivial group `S_1` is not simple. -/
theorem not_isSimpleGroup_one : ¬ IsSimpleGroup (SymmetricGroups 1) :=
  not_isSimpleGroup_of_subsingleton

/-- Let `n ≥ 3`. Then `S_n` is not simple: the alternating group, the kernel of the sign, is a proper
normal subgroup that contains the `3`-cycle `(1 2)(2 3) ≠ 1`. -/
theorem not_isSimpleGroup (hn : 3 ≤ n) : ¬ IsSimpleGroup (SymmetricGroups n) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  refine not_isSimpleGroup_of_hom Perm.sign
    (g := swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ * swap ⟨1, by omega⟩ ⟨2, by omega⟩)
    (g' := swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) (fun h => ?_) ?_ (sign_swap01 n (by omega))
  · have := congrArg (fun σ : Perm (Fin n) => σ ⟨0, by omega⟩) h
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne, Fin.ext_iff] at this
  · rw [map_mul, Perm.sign_swap h01, Perm.sign_swap h12]; decide

/-- The trivial group `S_1` is perfect. -/
theorem isPerfectGroup_one : IsPerfectGroup (SymmetricGroups 1) :=
  isPerfectGroup_of_subsingleton

/-- Let `n ≥ 2`. Then `S_n` is not perfect, since the sign maps it onto `{±1}`. -/
theorem not_isPerfectGroup (hn : 2 ≤ n) : ¬ IsPerfectGroup (SymmetricGroups n) :=
  not_isPerfectGroup_of_hom Perm.sign units_int_comm (sign_swap01 n hn)

end Catalogue.SymmetricGroups
