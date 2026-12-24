import Catalogue.CyclicGroupsOfPrimeOrder
import Catalogue.Properties.Support.SimpleGroups
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.SetTheory.Cardinal.Finite

/-! The properties of the cyclic groups `C_p` of prime order `p` that the record O000500 asserts:
`C_p` has order `p` (`natCard`), is abelian (`isCommutative`), cyclic (`isCyclicGroup`), simple
(`isSimpleGroup`), solvable (`isSolvableGroup`), nilpotent (`isNilpotentGroup`), and a `p`-group
(`isPGroup`), and is not perfect (`not_isPerfectGroup`). Commutativity, solvability, nilpotency, and the
`p`-group property hold for every natural number `p`. -/

namespace Catalogue.CyclicGroupsOfPrimeOrder

open Catalogue.Properties

/-- Let `p` be a natural number. Then `C_p \coloneqq \mathbb{Z}/p` has order `p`. -/
theorem natCard (p : ℕ) : Nat.card (CyclicGroupsOfPrimeOrder p) = p :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

/-- Let `p` be a natural number. Then `C_p` is abelian. -/
theorem isCommutative (p : ℕ) : IsCommutative (CyclicGroupsOfPrimeOrder p) :=
  ⟨⟨mul_comm⟩⟩

/-- Let `p` be a natural number. Then `C_p` is solvable. -/
theorem isSolvableGroup (p : ℕ) : IsSolvableGroup (CyclicGroupsOfPrimeOrder p) :=
  Group.isSolvable_of_comm mul_comm

/-- Let `p` be a natural number. Then `C_p` is nilpotent. -/
theorem isNilpotentGroup (p : ℕ) : IsNilpotentGroup (CyclicGroupsOfPrimeOrder p) :=
  inferInstanceAs (Group.IsNilpotent (CyclicGroupsOfPrimeOrder p))

/-- Let `p` be a natural number. Then `C_p` is a `p`-group. -/
theorem isPGroup (p : ℕ) : IsPGroup p (CyclicGroupsOfPrimeOrder p) :=
  IsPGroup.of_card (n := 1) ((natCard p).trans (pow_one p).symm)

variable (p : ℕ) [Fact p.Prime]

/-- Let `p` be a prime. Then `C_p` is cyclic. -/
theorem isCyclicGroup : IsCyclicGroup (CyclicGroupsOfPrimeOrder p) :=
  isCyclic_of_prime_card (natCard p)

/-- Let `p` be a prime. Then `C_p` is simple. -/
theorem isSimpleGroup : IsSimpleGroup (CyclicGroupsOfPrimeOrder p) :=
  isSimpleGroup_of_prime_card (natCard p)

/-- Let `p` be a prime. Then `C_p` is not perfect. -/
theorem not_isPerfectGroup : ¬ IsPerfectGroup (CyclicGroupsOfPrimeOrder p) := by
  intro h
  have := (isSimpleGroup p).toNontrivial
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup h (isSolvableGroup p)

end Catalogue.CyclicGroupsOfPrimeOrder
