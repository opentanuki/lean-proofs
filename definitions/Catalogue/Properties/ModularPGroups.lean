import Catalogue.ModularPGroups
import Catalogue.Properties.MetacyclicGroups

/-! The properties of the modular `p`-groups `M_{p^n}` of order `p^n` that the record O000710 asserts,
for a prime `p` and `n ≥ 3`: `M_{p^n}` is neither abelian nor cyclic, is a `p`-group, is nilpotent,
solvable, and supersolvable, and is neither simple nor perfect. The record takes `n ≥ 4` when
`p = 2`; the statements hold for `n ≥ 3` and every prime `p`. In Lean `M_{p^n}` is the metacyclic group
with `m = p^{n-1}`, `n = p`, `r = 1 + p^{n-2}`, and `t = 0`, so most statements are properties of the
metacyclic groups. -/

namespace Catalogue.ModularPGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies

variable (p n : ℕ)

/-- A prime is not zero. -/
theorem neZero_prime [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- The modulus `p^{n-1}` is not zero for a prime `p`. -/
theorem neZero_modulus [hp : Fact p.Prime] : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

attribute [local instance] neZero_prime neZero_modulus

variable [hp : Fact p.Prime] [Fact (3 ≤ n)]

/-- Let `p` be a prime and `n ≥ 3`. Then `M_{p^n}` has order `p^n`. -/
theorem natCard : Nat.card (ModularPGroups p n) = p ^ n := by
  have h3 : 3 ≤ n := Fact.out
  rw [ModularPGroups, MetacyclicGroups.natCard, ← pow_succ]
  congr 1; omega

/-- Let `p` be a prime and `n ≥ 3`. Then `1 + p^{n-2} ≢ 1 (mod p^{n-1})`, since `p^{n-1}` does not
divide `p^{n-2}`. -/
theorem r_ne_one : ((1 + p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) ≠ 1 := by
  have h3 : 3 ≤ n := Fact.out
  intro h
  rw [Nat.cast_add, Nat.cast_one, add_eq_left, ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (pow_pos hp.out.pos _) h
  have := Nat.pow_lt_pow_right hp.out.one_lt (show n - 2 < n - 1 by omega)
  omega

/-- Let `p` be a prime and `n ≥ 3`. Then `M_{p^n}` is not abelian. -/
theorem not_isCommutative : ¬ IsCommutative (ModularPGroups p n) := fun h =>
  r_ne_one p n (MetacyclicGroups.r_eq_one_of_isCommutative _ _ _ _ hp.out.two_le h)

/-- Let `p` be a prime and `n ≥ 3`. Then `M_{p^n}` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup (ModularPGroups p n) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative p n)

/-- Let `p` be a prime and `n ≥ 3`. Then `M_{p^n}` is a `p`-group. -/
theorem isPGroup : IsPGroup p (ModularPGroups p n) := IsPGroup.of_card (natCard p n)

/-- Let `p` be a prime and `n ≥ 3`. Then `M_{p^n}` is nilpotent, since it is a finite `p`-group. -/
theorem isNilpotentGroup : IsNilpotentGroup (ModularPGroups p n) :=
  isNilpotentGroup_of_isPGroup (isPGroup p n)

/-- Let `p` be a prime and `n ≥ 3`. Then `M_{p^n}` is supersolvable. -/
theorem isSupersolvableGroup : IsSupersolvableGroup (ModularPGroups p n) :=
  MetacyclicGroups.isSupersolvableGroup _ _ _ _

/-- Let `p` be a prime and `n ≥ 3`. Then `M_{p^n}` is solvable. -/
theorem isSolvableGroup : IsSolvableGroup (ModularPGroups p n) :=
  MetacyclicGroups.isSolvableGroup _ _ _ _

/-- Let `p` be a prime and `n ≥ 3`. Then `M_{p^n}` is not simple: the cyclic subgroup `⟨a⟩` of index
`p` is a proper nontrivial normal subgroup. -/
theorem not_isSimpleGroup : ¬ IsSimpleGroup (ModularPGroups p n) := by
  have h3 : 3 ≤ n := Fact.out
  refine MetacyclicGroups.not_isSimpleGroup _ _ _ _ ?_ hp.out.two_le
  calc 2 ≤ p := hp.out.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)

/-- Let `p` be a prime and `n ≥ 3`. Then `M_{p^n}` is not perfect. -/
theorem not_isPerfectGroup : ¬ IsPerfectGroup (ModularPGroups p n) := by
  refine MetacyclicGroups.not_isPerfectGroup _ _ _ _ ?_
  have := hp.out.two_le
  have := Nat.one_le_pow (n - 1) p hp.out.pos
  nlinarith

end Catalogue.ModularPGroups
