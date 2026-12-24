import Catalogue.ElementaryAbelianGroups
import Catalogue.Properties.Support.GroupFamilies

/-! The properties of the elementary abelian groups `C_p^n` that the record O000704 asserts: for a
prime `p`, the group `C_p^n` has order `p^n` (`natCard`), is abelian, nilpotent, solvable, and
supersolvable, is a `p`-group, is cyclic exactly when `n ≤ 1`, is simple exactly when `n = 1`, and is
perfect exactly when `n = 0`. In Lean `C_p^n` is `Multiplicative (Fin n → ZMod p)`. -/

namespace Catalogue.ElementaryAbelianGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies

variable (p n : ℕ)

/-- A prime is not zero. -/
theorem neZero [Fact p.Prime] : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

attribute [local instance] neZero

/-- Let `p` be a prime. Then `C_p^n` has order `p^n`. -/
theorem natCard [Fact p.Prime] : Nat.card (ElementaryAbelianGroups p n) = p ^ n := by
  simp [ElementaryAbelianGroups, Nat.card_eq_fintype_card]

/-- Let `p` be a prime. Then `C_p^n` is abelian. -/
theorem isCommutative [Fact p.Prime] : IsCommutative (ElementaryAbelianGroups p n) :=
  isCommutative_of_comm mul_comm

/-- Let `p` be a natural number. Then every element `x` of `C_p^n` satisfies `x^p = 1`. -/
theorem pow_prime_eq_one (x : ElementaryAbelianGroups p n) : x ^ p = 1 :=
  multiplicative_pow_eq_one (fun v => by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl) x

/-- Let `p` be a prime and `n ≤ 1`. Then `C_p^n` is cyclic: it is trivial for `n = 0` and of prime
order `p` for `n = 1`. -/
theorem isCyclicGroup [Fact p.Prime] (hn : n ≤ 1) : IsCyclicGroup (ElementaryAbelianGroups p n) := by
  interval_cases n
  · exact isCyclic_of_subsingleton
  · exact isCyclic_of_prime_card (p := p) (by rw [natCard, pow_one])

/-- Let `p` be a prime and `n ≥ 2`. Then `C_p^n` is not cyclic, since `x^p = 1` for every element `x`
while the order `p^n` is larger than `p`. -/
theorem not_isCyclicGroup [Fact p.Prime] (hn : 2 ≤ n) : ¬ IsCyclicGroup (ElementaryAbelianGroups p n) := by
  refine not_isCyclicGroup_of_pow_eq_one (Fact.out : p.Prime).pos (pow_prime_eq_one p n) ?_
  rw [natCard]
  calc p = p ^ 1 := (pow_one p).symm
    _ < p ^ n := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)

/-- Let `p` be a prime. Then `C_p^n` is a `p`-group. -/
theorem isPGroup [Fact p.Prime] : IsPGroup p (ElementaryAbelianGroups p n) :=
  fun x => ⟨1, by rw [pow_one]; exact pow_prime_eq_one p n x⟩

/-- Let `p` be a prime. Then `C_p^n` is nilpotent. -/
theorem isNilpotentGroup [Fact p.Prime] : IsNilpotentGroup (ElementaryAbelianGroups p n) :=
  isNilpotentGroup_of_comm mul_comm

/-- Let `p` be a prime. Then `C_p^n` is solvable. -/
theorem isSolvableGroup [Fact p.Prime] : IsSolvableGroup (ElementaryAbelianGroups p n) :=
  isSolvableGroup_of_comm mul_comm

/-- Let `p` be a prime. Then `C_p^n` is supersolvable. -/
theorem isSupersolvableGroup [Fact p.Prime] : IsSupersolvableGroup (ElementaryAbelianGroups p n) :=
  isSupersolvableGroup_of_comm_of_fintype mul_comm

/-- Let `p` be a prime. Then `C_p^1` is simple. -/
theorem isSimpleGroup [Fact p.Prime] : IsSimpleGroup (ElementaryAbelianGroups p 1) :=
  isSimpleGroup_of_prime_card (p := p) (by rw [natCard, pow_one])

/-- Let `p` be a prime and `n ≠ 1`. Then `C_p^n` is not simple: it is trivial for `n = 0`, and its
order `p^n` is not a prime for `n ≥ 2`. -/
theorem not_isSimpleGroup [Fact p.Prime] (hn : n ≠ 1) : ¬ IsSimpleGroup (ElementaryAbelianGroups p n) := by
  refine not_isSimpleGroup_of_comm mul_comm ?_
  rw [natCard]
  intro h
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Nat.not_prime_one (by simpa using h)
  · exact hn ((Nat.Prime.pow_eq_iff h).1 rfl).2

/-- Let `p` be a prime. Then `C_p^0` is trivial, hence perfect. -/
theorem isPerfectGroup_zero [Fact p.Prime] : IsPerfectGroup (ElementaryAbelianGroups p 0) :=
  isPerfectGroup_of_subsingleton

/-- Let `p` be a prime and `n ≥ 1`. Then `C_p^n` is not perfect. -/
theorem not_isPerfectGroup [Fact p.Prime] (hn : 1 ≤ n) : ¬ IsPerfectGroup (ElementaryAbelianGroups p n) := by
  have : Nontrivial (ElementaryAbelianGroups p n) := by
    rw [← Finite.one_lt_card_iff_nontrivial, natCard]
    exact Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  exact not_isPerfectGroup_of_comm mul_comm

end Catalogue.ElementaryAbelianGroups
