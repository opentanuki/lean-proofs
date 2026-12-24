import Catalogue.GeneralizedQuaternionGroups
import Catalogue.Properties.DicyclicGroups

/-! The properties of the generalized quaternion groups `Q_{2^n}` of order `2^n`, for `n ≥ 3`, that
the record O000708 asserts: `Q_{2^n}` is neither abelian nor cyclic, is a `2`-group, is nilpotent,
solvable, and supersolvable, and is neither simple nor perfect. In Lean `Q_{2^n}` is the dicyclic
group `Dic_{2^{n-2}}`, so each statement is the corresponding property of the dicyclic groups. -/

namespace Catalogue.GeneralizedQuaternionGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies

variable (n : ℕ)

/-- Let `n ≥ 3`. Then `2^{n-2} ≥ 2`. -/
theorem two_le_pow (hn : 3 ≤ n) : 2 ≤ 2 ^ (n - 2) :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right two_pos (by omega)

/-- Let `n ≥ 2`. Then `Q_{2^n}` has order `2^n`. -/
theorem natCard (hn : 2 ≤ n) : Nat.card (GeneralizedQuaternionGroups n) = 2 ^ n := by
  rw [GeneralizedQuaternionGroups, DicyclicGroups.natCard, show (4 : ℕ) = 2 ^ 2 from rfl,
    ← pow_add]
  congr 1; omega

/-- Let `n ≥ 3`. Then `Q_{2^n}` is not abelian. -/
theorem not_isCommutative (hn : 3 ≤ n) : ¬ IsCommutative (GeneralizedQuaternionGroups n) :=
  DicyclicGroups.not_isCommutative _ (two_le_pow n hn)

/-- Let `n ≥ 3`. Then `Q_{2^n}` is not cyclic. -/
theorem not_isCyclicGroup (hn : 3 ≤ n) : ¬ IsCyclicGroup (GeneralizedQuaternionGroups n) :=
  DicyclicGroups.not_isCyclicGroup _ (two_le_pow n hn)

/-- Let `n ≥ 3`. Then `Q_{2^n}` is a `2`-group, since its order is `2^n`. -/
theorem isPGroup (hn : 3 ≤ n) : IsPGroup 2 (GeneralizedQuaternionGroups n) :=
  IsPGroup.of_card (natCard n (by omega))

/-- Let `n ≥ 3`. Then `Q_{2^n}` is nilpotent, since it is a finite `2`-group. -/
theorem isNilpotentGroup (_hn : 3 ≤ n) : IsNilpotentGroup (GeneralizedQuaternionGroups n) :=
  DicyclicGroups.isNilpotentGroup (n - 2)

/-- Let `n ≥ 3`. Then `Q_{2^n}` is supersolvable. -/
theorem isSupersolvableGroup (_hn : 3 ≤ n) : IsSupersolvableGroup (GeneralizedQuaternionGroups n) :=
  DicyclicGroups.isSupersolvableGroup _

/-- Let `n ≥ 3`. Then `Q_{2^n}` is solvable. -/
theorem isSolvableGroup (_hn : 3 ≤ n) : IsSolvableGroup (GeneralizedQuaternionGroups n) :=
  DicyclicGroups.isSolvableGroup _

/-- Let `n ≥ 3`. Then `Q_{2^n}` is not simple. -/
theorem not_isSimpleGroup (_hn : 3 ≤ n) : ¬ IsSimpleGroup (GeneralizedQuaternionGroups n) :=
  DicyclicGroups.not_isSimpleGroup _

/-- Let `n ≥ 3`. Then `Q_{2^n}` is not perfect. -/
theorem not_isPerfectGroup (_hn : 3 ≤ n) : ¬ IsPerfectGroup (GeneralizedQuaternionGroups n) :=
  DicyclicGroups.not_isPerfectGroup _ Nat.one_le_two_pow

end Catalogue.GeneralizedQuaternionGroups
