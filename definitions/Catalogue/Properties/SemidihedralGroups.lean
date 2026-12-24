import Catalogue.SemidihedralGroups
import Catalogue.Properties.MetacyclicGroups

/-! The properties of the semidihedral groups `SD_{2^n}` of order `2^n`, for `n ≥ 4`, that the record
O000709 asserts: `SD_{2^n}` is neither abelian nor cyclic, is a `2`-group, is nilpotent, solvable,
and supersolvable, and is neither simple nor perfect. In Lean `SD_{2^n}` is the metacyclic group with
`m = 2^{n-1}`, `n = 2`, `r = 2^{n-2} - 1`, and `t = 0`, so most statements are properties of the
metacyclic groups. -/

namespace Catalogue.SemidihedralGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies

variable (n : ℕ)

/-- The modulus `2^{n-1}` is not zero. -/
theorem neZero_modulus : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩

attribute [local instance] neZero_modulus

variable [Fact (4 ≤ n)]

/-- Let `n ≥ 4`. Then `SD_{2^n}` has order `2^n`. -/
theorem natCard : Nat.card (SemidihedralGroups n) = 2 ^ n := by
  have h4 : 4 ≤ n := Fact.out
  rw [SemidihedralGroups, MetacyclicGroups.natCard, ← pow_succ]
  congr 1; omega

/-- Let `n ≥ 4`. Then `2^{n-2} - 1 ≢ 1 (mod 2^{n-1})`. -/
theorem r_ne_one : ((2 ^ (n - 2) - 1 : ℕ) : ZMod (2 ^ (n - 1))) ≠ 1 := by
  have h4 : 4 ≤ n := Fact.out
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega]
  intro h
  have h' : ((2 ^ (k + 2) - 1 : ℕ) : ZMod (2 ^ (k + 3))) = ((1 : ℕ) : ZMod (2 ^ (k + 3))) := by
    rw [h, Nat.cast_one]
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  have hp : 4 ≤ 2 ^ (k + 2) :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right two_pos (by omega)
  have hs : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ]; ring
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  omega

/-- Let `n ≥ 4`. Then `SD_{2^n}` is not abelian. -/
theorem not_isCommutative : ¬ IsCommutative (SemidihedralGroups n) := fun h =>
  r_ne_one n (MetacyclicGroups.r_eq_one_of_isCommutative _ _ _ _ le_rfl h)

/-- Let `n ≥ 4`. Then `SD_{2^n}` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup (SemidihedralGroups n) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative n)

/-- Let `n ≥ 4`. Then `SD_{2^n}` is a `2`-group. -/
theorem isPGroup : IsPGroup 2 (SemidihedralGroups n) := IsPGroup.of_card (natCard n)

/-- Let `n ≥ 4`. Then `SD_{2^n}` is nilpotent, since it is a finite `2`-group. -/
theorem isNilpotentGroup : IsNilpotentGroup (SemidihedralGroups n) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isNilpotentGroup_of_isPGroup (isPGroup n)

/-- Let `n ≥ 4`. Then `SD_{2^n}` is supersolvable. -/
theorem isSupersolvableGroup : IsSupersolvableGroup (SemidihedralGroups n) :=
  MetacyclicGroups.isSupersolvableGroup _ _ _ _

/-- Let `n ≥ 4`. Then `SD_{2^n}` is solvable. -/
theorem isSolvableGroup : IsSolvableGroup (SemidihedralGroups n) :=
  MetacyclicGroups.isSolvableGroup _ _ _ _

/-- Let `n ≥ 4`. Then `SD_{2^n}` is not simple: the cyclic subgroup `⟨r⟩` of index two is a proper
nontrivial normal subgroup. -/
theorem not_isSimpleGroup : ¬ IsSimpleGroup (SemidihedralGroups n) := by
  have h4 : 4 ≤ n := Fact.out
  refine MetacyclicGroups.not_isSimpleGroup _ _ _ _ ?_ le_rfl
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right two_pos (by omega)

/-- Let `n ≥ 4`. Then `SD_{2^n}` is not perfect. -/
theorem not_isPerfectGroup : ¬ IsPerfectGroup (SemidihedralGroups n) := by
  refine MetacyclicGroups.not_isPerfectGroup _ _ _ _ ?_
  have := Nat.one_le_two_pow (n := n - 1)
  omega

end Catalogue.SemidihedralGroups
